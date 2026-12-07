import assert from 'node:assert/strict';
import {analyze,check} from '../packages/dari-core/src/compiler.ts';
import {ModelCheckFailure} from '../packages/dari-core/src/model.ts';
import {SourceOffsets} from '../packages/dari-core/src/source.ts';
import {createFixtureModel} from '../packages/dari-core/src/testing/model.ts';
const {model}=createFixtureModel();
const refusal='dimension is not authorized for grouping';
function rejected(source:string,message:string,expression?:string){
 const span=expression?new SourceOffsets(source).toBytes(source.indexOf(expression),source.indexOf(expression)+expression.length):undefined;
 const checker={...model,check_type(){throw new ModelCheckFailure([{message,locs:span?[{source:'<input>',start:{offset:span.start},end:{offset:span.end}}]:[]}]);}};
 const result=analyze(source,checker);
 assert.equal(result.diagnostics.length,1);
 return result.diagnostics[0];
}
const ungrouped='data result=query_remote! {let a=from(demo::DeviceKpi);let output=a |> project({name:a.name,owner:a.tenant_id,cpu:a.cpu_usage});output |> order_by(desc(output.cpu)) |> top(5)};answer tree! {Answer []};';
const missing=rejected(ungrouped,refusal,'a.tenant_id');
assert.equal(missing.code,'model-grouping');assert.equal(missing.expression,'a.tenant_id');
assert.match(missing.suggestion!,/group_by_identity\(a\)/);
assert.match(missing.suggestion!,/源节点的引用字段不自动成为目标身份/);
assert.equal(missing.at,ungrouped.indexOf('a.tenant_id'));
const grouped=ungrouped.replace('let output=a |>','let grouped=a |> group_by_identity(a);let output=grouped |>');
const invalid=rejected(grouped,refusal,'a.name');
assert.equal(invalid.code,'model-grouping');assert.match(invalid.reason!,/已经按身份分组/);
assert.match(invalid.suggestion!,/保留记录粒度/);
assert(!invalid.suggestion!.includes('group_by_identity(a)'),'Do not advise repeating an existing grouping');
const optional='data picked:Option(demo::TenantId)=None;data result=query_remote! {let a=from(demo::DeviceKpi);let filtered=a |> filter(a.name == "A") |> filter(a.tenant_id == picked);let output=filtered |> project({name:a.name});output |> order_by(asc(output.name)) |> top(5)};answer tree! {Answer []};';
const parameter=rejected(optional,'Nullable filter parameter requires explicit unwrap_or!(comparison, False) or True','a.tenant_id == picked');
assert.equal(parameter.code,'model-optional-predicate');
assert.match(parameter.suggestion!,/unwrap_or!\(a.tenant_id == picked, False\)/);
assert(!parameter.suggestion!.includes('a.name'));
assert.equal(parameter.at,optional.indexOf('a.tenant_id'));
const bool=rejected(optional,'Predicate requires Bool; got Option(Bool)','a.tenant_id == picked');
assert.equal(bool.code,'model-optional-predicate');assert.match(bool.reason!,/可空参数/);
const compound=optional.replace('data picked:Option(demo::TenantId)=None;', 'data request:Schema({picked:Option(demo::TenantId)})=input();').replace('filter(a.name == "A") |> ', '').replace('filter(a.tenant_id == picked)', 'filter(a.tenant_id == request.picked || a.tenant_id != request.picked)');
const compoundDiagnostic=rejected(compound,'Predicate requires Bool; got Option(Bool)','a.tenant_id == request.picked');
assert.equal(compoundDiagnostic.expression,'a.tenant_id == request.picked || a.tenant_id != request.picked');
assert.equal(compoundDiagnostic.reason!.match(/是可空参数/g)?.length,2);
assert.match(compoundDiagnostic.suggestion!,/unwrap_or!\(a.tenant_id == request\.picked \|\| a.tenant_id != request\.picked, False\)/);
// Context diagnoses discriminate Table from an already optional row.
const table=analyze('data rows=table([{n:1}]);data picked=take_opt(rows);answer tree! {Answer []};').diagnostics[0];
assert.equal(table.code,'plan-operator-context');assert.match(table.suggestion!,/from\(rows\)/);
const row=analyze('data input=table([{n:1}]);data rows=query! {from(input) |> take_opt()};data picked=take_opt(rows);answer tree! {Answer []};').diagnostics[0];
assert.equal(row.code,'plan-operator-context');assert.match(row.reason!,/已经是可选单行/);assert.match(row.suggestion!,/map_opt\(rows, \$\.field\)/);
assert.throws(()=>check('data picked=take_opt();answer tree! {Answer []};'),/requires a query pipeline context/);
console.log('Model repairs: located grouping guidance, stable identity versus reference, explicit nullable comparison and plan-context suggestions passed');

const detail=rejected(ungrouped,'graph raw projection crosses a multiplying relation; declare row_grain association for explicit relationship rows, or use correlated EXISTS to retain root row grain');
assert.equal(detail.code,'relation-detail-grain');
assert.match(detail.suggestion!,/根实体且对端只用于筛选时，使用 exists/);
assert.match(detail.suggestion!,/对端实体时，.*group_by_identity/);
assert.match(detail.suggestion!,/一对关联实体时，.*两侧身份/);
const joined='data result=query_remote! {let root=from(demo::DeviceKpi);let peer=from(demo::Peer);let linked=root |> connect(demo::children,root,peer);let output=linked |> project({name:peer.name});output |> order_by(asc(output.name)) |> top(5)};answer tree! {Answer []};';
const connectedModel={
 ...model,
 datasets:{...model.datasets,'demo::Peer':{...model.datasets['demo::DeviceKpi'],id:'peer',symbol:'demo::Peer',members:{name:{...model.datasets['demo::DeviceKpi'].members.name,owner:'peer'}}}},
 relations:{'demo::children':{kind:'relation' as const,id:'children',symbol:'demo::children',from:'fixture/device_kpi',to:'peer',fromCardinality:'One' as const,toCardinality:'Many0' as const}},
 check_type(){
  const rootSpan=new SourceOffsets(joined).toBytes(joined.indexOf('demo::DeviceKpi'),joined.indexOf('demo::DeviceKpi')+'demo::DeviceKpi'.length)!;
  throw new ModelCheckFailure([{
   message:'graph raw projection crosses a multiplying relation [graph_edges] [{"relation":"children","from":"node_0","to":"node_1"}]',
   locs:[{source:'<input>',start:{offset:rootSpan.start},end:{offset:rootSpan.end}}]
  }]);
 }
};
const locatedDetail=analyze(joined,connectedModel).diagnostics[0];
assert.equal(locatedDetail.code,'relation-detail-grain');
assert.equal(locatedDetail.at,joined.indexOf('connect(demo::children'));
assert.equal(locatedDetail.expression,'connect(demo::children,root,peer)');
const aggregate=rejected(ungrouped,'graph measure source may be multiplied by a joined relation; use correlated EXISTS for qualification');
assert.equal(aggregate.code,'relation-grain');
assert.match(aggregate.suggestion!,/度量/);
