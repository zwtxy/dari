import {isCalendarPart} from './calendar.ts';
import {datasetKeys} from './dataset.ts';
import {lowerNodeRanking} from './node-ranking.ts';
import type {DatasetSymbol,RelationSymbol,UnionNodeSpec,UnionSet} from './model.ts';
import {SourceOffsets,type SourceEvidence} from './source.ts';
import {builtinComponents,commonAttributes,componentContract,type ComponentContract} from './components.ts';
import {calendarTypes,calendarFunctions} from './calendar.ts';
import {precision} from './format.ts';
import {validateTimeFormat,type TimeFormat} from './time-display.ts';
import {sharedTypes,semantic,timeType} from './shared-types.ts';
import {instantWireCodec,scaleDuration} from './time-values.ts';
import {aggregateNames,displayBinding,type Selection,selectMember,hasPlanBindings,lowerPlanBindings,composeRemotePlans} from './bindings.ts';
import {requireTraits,selectMembers,collectionCount} from './union-traits.ts';
import {lowerNodeBindings,resolvePublicEndpoints,relationForEndpoints,virtualEndpointSuggestion,datasetNavRoles} from './node-bindings.ts';
import {faultDiagnostic,DiagnosticCollector,DiagnosticFailure,UpstreamTypeUnavailable,modelErrorText,type WarnReporter} from './diagnostics.ts';
import {findDataset,encodeIntent,proofTarget,verifyReceipt,storage,ModelCheckFailure,normalizeModelDiagnostic} from './model.ts';
import type {ModelCheckPort as ModelPort,ModelDiagnostic,CheckedIntent,IntentType,QueryExprType,QueryOperation,ScanSource} from './model.ts';
import {parse,Fault,type FaultDetails,type Node} from './syntax.ts';
import {presentationLimit,MAX_TOP_ROWS,MAX_RESULT_ROWS,MAX_PIVOT_COLUMNS,MAX_PIVOT_TABLE_COLUMNS,type ResultContract,type Ordering} from './plan.ts';
import {primaryCodecs} from './primary-codecs.ts';
import type {HostPort} from './host.ts';
export const editorFunctions=[
 'from','from_union!','union_all!','project','filter','group_by','order_by','asc','desc',
 'nth','top','into_opt','into_one','fit_to_view','connect','exists','pair',
 'distinct','top_per','wide_per','truncate_per','pivot','include_empty',
 'input','table','count','count_distinct','count_if','sum','avg','min','max','lookup!','convert!','unwrap_or','or',
 'deny_none','allow_none','is_some','is_none','is_empty','map_opt','ratio','growth_rate','difference',
 'round','concat','case_when','contains','not_contains','starts_with','ends_with','contains_exact','starts_with_exact','ends_with_exact','in_subnet','not_in_subnet',
 'instant_from_epoch_millis','milliseconds','seconds','minutes','hours','days',
 'time_bucket','fixed_bucket','time_window',
 ...Object.keys(calendarFunctions)
];
export type Type={kind:string;name?:string;modelLogical?:string;wireStorage?:string;displayName?:string;semantic?:string;conversionUnit?:{quantity:string;scale:number};measure?:{metric:string;quant:string};presentation?:{multiplier:number;suffix:string;precision?:number};meanResult?:Type;inner?:Type;fields?:Record<string,Type>;input?:Type;output?:Type;codec?:import('./model.ts').ValueCodec};
export type Binding={internal?:boolean;type:Type;ast:Node;kind:string;modelPlan?:unknown;pivot?:import('./model.ts').PivotOptions;viewport?:import('./model.ts').ViewportContract;includeTotal?:boolean;hasBoundaryTie?:boolean;parameters?:Node[];result?:ResultContract};
export type CheckedReference={at:number;path:string[];type:Type;rootType:Type;symbol?:string};
export type CheckedTreeNode={at:number;name:string;contract?:ComponentContract;attributes:{at:number;name:string;type?:Type}[]};
export type Program={treeNodes:CheckedTreeNode[];references:CheckedReference[];types:Map<string,Type>;bindings:Map<string,Binding>;answer:string;source:string;warnings:import('./diagnostics.ts').Diagnostic[];model?:ModelPort;modelContractId?:string;modelImplementationId?:string;contextType?:Type;contextContractId?:string;host?:HostPort};
const scalar=(name:string):Type=>sharedTypes[name]??{kind:'scalar',name,codec:primaryCodecs[name]};
export const builtinTypes:Readonly<Record<string,Type>>=Object.freeze(Object.fromEntries([
 ...['Int','Float','String','Bool',...Object.keys(sharedTypes)].map(n=>[n,scalar(n)] as const),...Object.entries(calendarTypes)
]));
export const contextSelectors:Readonly<Record<string,{key:string;type:Type;description:string}>>=Object.freeze({
 'Context::Now':{key:'epochMillis',type:scalar('Instant'),description:'同次执行缓存的当前时刻，返回 Instant'},
 'Context::ClientTz':{key:'timeZone',type:scalar('TimeZone'),description:'客户端地区时区，返回 TimeZone；缺失或无效时拒绝执行'}
});
export const optional=(t:Type):Type=>t.kind==='option'?t:{kind:'option',inner:t};
export const present=(t:Type):Type=>t.kind==='option'?t.inner!:t;
const numeric=(type:Type):boolean=>{let t=present(type);if(t.codec?.variants||t.name?.startsWith('Reference('))return false;while(t.kind==='nominal')t=t.inner!;return t.name==='Int'||t.name==='Float';};
export function show(t:Type):string{if(t.kind==='pivot')return 'Pivot('+['index','key','value'].map(key=>show(t.fields![key])).join(', ')+')';if(t.kind==='schema')return 'Schema({'+Object.entries(t.fields!).map(([n,t])=>n+': '+show(t)).join(', ')+'})';if(t.kind==='array')return 'Array('+(t.inner?show(t.inner):'?')+')';if(['option','table','viewport'].includes(t.kind))return (t.kind==='option'?'Option':t.kind==='viewport'?'Viewport':'Table')+'('+show(t.inner!)+')';return t.displayName??t.name??t.kind;}
export const same=(a:Type,b:Type):boolean=>a.kind===b.kind&&((a.kind==='schema'||a.kind==='pivot')?Object.keys(a.fields!).length===Object.keys(b.fields!).length&&Object.entries(a.fields!).every(([k,t])=>!!b.fields![k]&&same(t,b.fields![k])):a.kind==='option'||a.kind==='table'||a.kind==='viewport'?same(a.inner!,b.inner!):a.name===b.name);
const err=(n:Node,message:string,details:FaultDetails={}):never=>{throw new Fault(message,n.at,{...(n.k==='call'?{expression:expressionHint(n)}:{}),...details});};
export function projectionType(input:Type,path:readonly string[]):Type {
 let current=input,shortCircuit=false;
 for(const segment of path){
  const unwrap=segment.endsWith('?'),key=unwrap?segment.slice(0,-1):segment;
  if(!['schema','range'].includes(current.kind))throw Error('Cannot project '+key+' on '+show(current)+'; prepare optional or computed values before selecting a field');
  if(!Object.hasOwn(current.fields!,key))throw Error('Unknown field '+key+' in $.'+path.join('.')+'; examples: '+Object.keys(current.fields!).slice(0,8).join(', '));
  current=current.fields![key];
  if(unwrap){if(current.kind!=='option')throw Error('? requires Option(T) at $.'+path.join('.'));current=current.inner!;shortCircuit=true;}
 }
 return shortCircuit?optional(current):current;
}
function checkedProjection(n:Node,input:Type):Type {try{const output=projectionType(input,n.path);n.checkedType={kind:'projection',input,output};return output;}catch(error){return err(n,(error as Error).message);}}

function expressionHint(n:Node):string|undefined {
 if(n.k==='current')return '$';
 if(n.k==='nav'){const b=expressionHint(n.base);return b?b+'->'+n.role:undefined;}
 if(n.k==='bind'){const v=expressionHint(n.value);return v?v+' as '+(n.displayName??n.name):undefined;}
 if(n.k==='ref')return (n.displayPath??n.path).map((key:string|number,i:number)=>typeof key==='number'?'['+key+']':(i?'.':'')+key).join('');
 if(n.k==='literal')return n.value===null?'None':typeof n.value==='boolean'?n.value?'True':'False':JSON.stringify(n.value);
 if(n.k==='binary'){const a=expressionHint(n.left),b=expressionHint(n.right);return a&&b?'('+a+' '+n.op+' '+b+')':undefined;}
 if(n.k==='call'){const args=n.args.map(expressionHint);return args.every((a:unknown)=>a!==undefined)?['unwrap_or','or'].includes(n.name)&&args.length===2?args[0]+' |> '+n.name+'('+args[1]+')':n.name+'('+args.join(', ')+')':undefined;}
 return undefined;
}
const bool=(n:Node,t:Type)=>{
 if(t.kind==='scalar'&&t.name==='Bool')return;
 const nullable=t.kind==='option'&&t.inner?.name==='Bool',hint=expressionHint(n);
 err(n,'Predicate requires Bool; got '+show(t),nullable?{code:'nullable-predicate',reason:'可空比较或计算可能返回空值，条件需要明确的 True 或 False',suggestion:'仅当空值应表示不满足时，使用 '+(hint?'('+hint+') |> unwrap_or(False)':'unwrap_or 为该条件指定 False 默认值')+'；若空值应让条件成立，可选择 True 或单独表达空值条件'}:{code:'predicate-type',reason:'条件必须是 Bool；数值、文本和可选行没有隐式真假转换',suggestion:'数值或文本请显式比较；可空值使用 is_some/is_none；可选行在 tree! 中使用 if let Some 解构'});
};
const compatible=(a:Type,b:Type):boolean=>same(a,b)||a.kind==='option'&&(b.name==='None'||compatible(a.inner!,b))||a.name==='Float'&&b.name==='Int';
function newtypeConstructor(target:Type,input:Type):string|undefined {
 if(target.kind==='nominal'&&!target.codec?.variants&&target.inner&&
  !target.displayName?.startsWith('Reference(')&&compatible(target.inner,input))return show(target);
}
const sameQuantityFamily=(a:Type,b:Type):boolean=>!!a.conversionUnit&&!!b.conversionUnit&&a.conversionUnit.quantity===b.conversionUnit.quantity;
const metricsCompatible=(a:Type,b:Type):boolean=>!a.measure||!b.measure||a.measure.metric===b.measure.metric&&a.measure.quant===b.measure.quant;
function comparableTypes(left:Type,right:Type,op:string,model?:ModelPort):boolean {
 if(sameQuantityFamily(left,right))return true;
 if(!metricsCompatible(left,right))return false;
 if(op==='=='||op==='!='){
  if(comparesReferenceAndIdentity(left,right)||comparesReferenceAndIdentity(right,left))return true;
  const target=(type:Type)=>type.modelLogical?.replace(/^Reference\(([^()]+)\)$/,'$1');
  const a=target(left),b=target(right);
  if(model?.identityLifts?.some(({concrete,abstract_type})=>
   concrete===a&&abstract_type===b||concrete===b&&abstract_type===a))return true;
 }
 return same(left,right)||[left,right].every(type=>type.kind==='scalar'&&['Int','Float'].includes(type.name??''));
}
function comparesReferenceAndIdentity(left:Type,right:Type):boolean {
 const reference=present(left).displayName??'';
 return reference==='Reference('+show(present(right))+')';
}
function comparisonSuggestion(left:Type,right:Type):string {
 if(comparesReferenceAndIdentity(left,right)||comparesReferenceAndIdentity(right,left))return '用 dari_kg_routes 查找实体关系，再用 connect(Relation) 关联';
 const enumeration=[present(left),present(right)].find(type=>type.codec?.variants);
 if(enumeration)return '使用 '+show(enumeration)+'::Variant 形式的已发布成员，或引用同类型的值';
 const constructor=newtypeConstructor(present(left),present(right))??
  newtypeConstructor(present(right),present(left));
 return constructor?'用 '+constructor+'(...) 显式构造同一业务类型的比较值':'比较同一业务类型的值；时间表示不同则先显式转换到同一时间类型';
}

function modelPresence(root:number,pair:ScanSource['pair'],steps:QueryOperation[],nodeCount:number,causes?:Map<number,RelationSymbol>):Map<number,boolean>{
 const presence=new Map<number,boolean>([[root,false]]);
 if(pair)presence.set(pair.right,false);
 for(let pass=0;pass<nodeCount;pass++)for(const edge of steps){
  if(edge.kind!=='connect'||presence.has(edge.from)===presence.has(edge.to))continue;
  const forward=presence.has(edge.from),origin=forward?edge.from:edge.to,target=forward?edge.to:edge.from,cardinality=forward?edge.relation.toCardinality:edge.relation.fromCardinality;
  presence.set(target,!edge.required&&(edge.allowMissing||cardinality==='Optional'||!!presence.get(origin)&&cardinality==='One'));
  const cause=cardinality==='Optional'?edge.relation:cardinality==='One'?causes?.get(origin):undefined;
  if(cause&&!edge.required)causes?.set(target,cause);
 }
 return presence;
}
function mismatchDetails(wanted:Type,got:Type):FaultDetails {return got.kind==='option'&&same(wanted,got.inner!)?{code:'nullable-value',reason:'需要非空值，但表达式可能为空',suggestion:'若有业务默认值，用 unwrap_or；若来自表字段且允许丢弃空值行，在 project 的字段最外层使用 deny_none'}:{code:'type-mismatch',reason:'期望类型与表达式的业务类型或容器形态不一致',suggestion:'保留业务类型约束，核对输入契约和投影；不要只按底层存储类型强行转换'};}
export function check(source:string,model?:ModelPort,options:CheckOptions={}):Program{
 const diagnostics=new DiagnosticCollector();
 try{return checkProgram(source,model,options,diagnostics);}catch(e){if(e instanceof DiagnosticFailure)throw e;if(e instanceof Fault){diagnostics.report(faultDiagnostic(e,'syntax'));throw new DiagnosticFailure(source,diagnostics.list());}throw e;}
}
export type CheckOptions={contextType?:Type;contextContractId?:string;host?:HostPort};
export function analyze(source:string,model?:ModelPort,options:CheckOptions={}):{program?:Program;diagnostics:import('./diagnostics.ts').Diagnostic[]}{
 const diagnostics=new DiagnosticCollector();
 try{return {program:checkProgram(source,model,options,diagnostics,true),diagnostics:diagnostics.list()};}
 catch(error){if(error instanceof Fault){diagnostics.report(faultDiagnostic(error,'syntax'));return {diagnostics:diagnostics.list()};}throw error;}
}
function checkProgram(source:string,model?:ModelPort,options:CheckOptions={},diagnostics=new DiagnosticCollector(),partial=false):Program{
 const p:Program={treeNodes:[],references:[],types:new Map(Object.entries(builtinTypes)),bindings:new Map(),answer:'answer',source,warnings:[],model,modelContractId:model?.contractId,modelImplementationId:model?.implementationId,contextType:options.contextType,contextContractId:options.contextContractId,host:options.host};
 const failed=new Set<string>();let asset:string|undefined;
 const warn:WarnReporter=d=>{
  const expression=d.expression??(d.end!==undefined?source.slice(d.at,d.end):undefined);
  const entry:import('./diagnostics.ts').Diagnostic={...d,expression,stage:d.stage??'model',asset,severity:'warning'};
  if(!p.warnings.some(existing=>existing.at===entry.at&&existing.code===entry.code))p.warnings.push(entry);
 };
 const intentNullability=new WeakMap<IntentType,Map<string,boolean>>();
 const intentColumnTypes=new WeakMap<IntentType,Map<string,Type>>();
 const modelLocations=new WeakMap<object,Node>();
 const sourceOffsets=new SourceOffsets(source);
 function sourceEvidence(value:object):SourceEvidence|undefined {
  const node=modelLocations.get(value);if(!node)return;
  const span=sourceOffsets.toBytes(node.sourceStart??node.at,node.end??node.at);
  const fields=node.k==='object'?Object.fromEntries(node.fields.map((f:Node)=>[f.name,sourceOffsets.toBytes(f.at,f.keyEnd??f.at+f.name.length)]).filter((entry:any)=>entry[1])):undefined;
  if(node.k==='object'&&value===node.modelPivotOptions){
   for(const field of node.fields){
    const span=sourceOffsets.toBytes(field.value.sourceStart??field.value.at,field.value.end??field.value.at);
    if(span)fields![field.name]=span;
   }
  }
  return {span,fields};
 }
 function formatModelDiagnostic(d:ModelDiagnostic,intent:IntentType,query:Node,focus?:{start:number;end:number}):Fault{
  if(intent.source.kind!=='scan'&&focus){
   const leaves=(plan:IntentType):IntentType[]=>plan.source.kind==='scan'?[plan]:plan.source.inputs.flatMap(leaves);
   const matching=leaves(intent).filter(plan=>plan.source.kind==='scan'&&[...plan.source.nodes,...plan.steps].some(item=>{
    const node=modelLocations.get(item);
    return node&&(node.sourceStart??node.at)<=focus.start&&(node.end??node.at)>=focus.end;
   }));
   if(matching.length===1){intent=matching[0];query=modelLocations.get(intent)??query;}
  }
  const scan=intent.source.kind==='scan'?intent.source:undefined;
  const nodes=scan?.nodes??[];
  const names=new Map<string,string>();
  function collect(n:Node){
   if(n.k==='ref'&&n.displayPath)names.set(n.path[0],n.displayPath[0]);
   for(const value of Object.values(n)){
    if(Array.isArray(value)){for(const child of value)if(child&&typeof child==='object'&&'k'in child)collect(child);}
    else if(value&&typeof value==='object'&&'k'in value)collect(value as Node);
   }
  }
  collect(query);
  for(const [i,binding]of query.bindings.entries()){
   const node=nodes[i],alias=names.get(binding.name)??node?.dataset.symbol??binding.name;
   names.set(node?.id??binding.name,alias);names.set('r'+i,alias);
   if(node)for(const member of Object.values(node.dataset.members))names.set(node.id+'_'+member.id,alias+'.'+member.symbol);
  }
  const relationNames=new Map<string,string>();
  for(const rel of Object.values(model?.relations??{}))relationNames.set(rel.id,rel.symbol);
  for(const rel of model?.inheritedRelations??[])if(!relationNames.has(rel.id)&&rel.inherited_from)relationNames.set(rel.id,rel.inherited_from);
  const surface=(text:string|undefined):string|undefined=>text
   ?.replace(/types\/[A-Za-z0-9_%.-]+/g,id=>{
    const published=Object.values(model?.types??{}).find(t=>t.modelLogical===id);
    return published?show(published):id;
   })
   .replace(/(joined relation:\s*|关系\s+)([A-Za-z0-9_%./:-]+)/g,(_,prefix,id)=>prefix+(relationNames.get(id)??id))
   .replace(/relations\/([A-Za-z0-9_%./:-]+)/g,(full,id)=>relationNames.get(id)??full)
   .replace(/\b(?:__node_\d+|node_\d+|r\d+)(?:_[A-Za-z0-9_]+)?\b/g,name=>names.get(name)??name)
   .replace(/@local\/(?:\d+\/)+([A-Za-z_][A-Za-z_0-9]*)/g,'$1');
  const message=surface(d.message)!;
  const reason=surface(d.reason);
  const suggestion=surface(d.suggestion);
  const at=focus?.start??query.at,end=focus?.end,expression=focus?source.slice(focus.start,focus.end):undefined;
  if(!d.code){
   if(/\$\.pivot_rank: unknown field/.test(message))return new Fault(message,at,{
    stage:'model',code:'model-protocol',end,expression,reason:'模型内部的查询结果格式与解码契约不一致',
    suggestion:'将此诊断交给模型维护者，保持当前查询的业务口径'
   });
   const fieldUnknown=/\$\.([^:\s]+): unknown field/.exec(message);
   if(fieldUnknown){
    const peer=fieldUnknown[1].startsWith('@peer_');
    return new Fault(message,at,{
     stage:'model',code:'model-protocol',end,expression,
     reason:peer?'模型解码时期望保留关联键列 '+fieldUnknown[1]+'，常见于连接后投影列或桥接键未对齐':'模型解码契约期望字段 '+fieldUnknown[1]+'，实际查询上下文或投影结构未包含该字段',
     suggestion:peer?'检查 connect/project 中的连接节点与投影列是否完整，或将此诊断交给模型维护者':'检查当前函数/上下文（如 convert! 的目标单位或 project 投影结构）是否受支持，或将该问题反馈给模型维护者'
    });
   }
  }
  return new Fault(message,at,{stage:'model',code:d.code??'model-capability',end,expression,reason,suggestion});
 }
 function modelFailure(error:unknown,intent:IntentType,query:Node,focus?:{start:number;end:number}):Fault{
  const modelDiagnostics=(error as ModelCheckFailure|undefined)?.diagnostics;
  if(error instanceof Error&&Array.isArray(modelDiagnostics)&&modelDiagnostics.every(d=>typeof d.message==='string')){
   const findings=modelDiagnostics.map(d=>{
    const normalized=normalizeModelDiagnostic(d);
    const valid=(Array.isArray(normalized.locs)?normalized.locs:[]).flatMap(loc=>loc?.source==='<input>'&&loc.start&&loc.end?(()=>{const range=sourceOffsets.toChars({start:loc.start.offset,end:loc.end.offset});return range?[range]:[];})():[]);
    const formatted=formatModelDiagnostic(normalized,intent,query,valid[0]);
    return {at:formatted.at,...formatted.details,message:formatted.message,stage:'model' as const,related:normalized.locs};
   });
   if(findings.length)return new DiagnosticFailure(source,findings);
  }
  const rawMessage=error instanceof Error&&typeof error.message==='string'?error.message:modelErrorText(error);
  const normalized=normalizeModelDiagnostic({message:rawMessage});
  return formatModelDiagnostic({...normalized,message:normalized.code?normalized.message:modelErrorText(rawMessage)},intent,query,focus);
 }
 function finding(error:unknown){if(error instanceof DiagnosticFailure){for(const d of error.diagnostics)diagnostics.report(d);return;}if(error instanceof UpstreamTypeUnavailable)return;if(!(error instanceof Fault))throw error;diagnostics.report(faultDiagnostic(error,'type',asset));}
 function calculation(n:Node,t:Type,operation:string){const policy=present(t).codec?.operations;if(policy&&!policy.includes(operation))err(n,show(t)+' does not allow '+operation+'; allowed calculations: '+policy.join(', '),{code:'business-operation',reason:'业务类型只允许其契约发布的计算，物理数值表示相同不代表算子可互换',suggestion:'使用该类型允许的计算；若是不同指标的并列展示，保留各自类型并使用宽表多序列，不剥离类型来绕过限制'});}
 function ordering(n:Node,t:Type){const codec=present(t).codec;if(codec?.variants&&!codec.order?.length)err(n,show(t)+' has no declared business ordering',{code:'business-ordering',reason:'语义分类投影不继承原始字符串或整数的排序能力',suggestion:'选择 raw 字段排序，或由模型通过独立的业务排序 property 声明次序'});calculation(n,t,'Compare');}
 function settle<T,R>(items:T[],work:(item:T)=>R):R[]{let invalid=false;const result:R[]=[];for(const item of items){try{result.push(work(item));}catch(error){finding(error);invalid=true;}}if(invalid)throw new UpstreamTypeUnavailable();return result;}
 for(const [name,t]of [...Object.entries(options.host?.types??{}),...Object.entries(model?.types??{})]){if(p.types.has(name))throw new Fault('Duplicate model type '+name,0);p.types.set(name,t);}
 function type(n:Node):Type{
  if(n.k==='schema'){const fields:Record<string,Type>=Object.create(null);settle(n.fields,(f:Node)=>{if(Object.hasOwn(fields,f.name))err(f,'Duplicate schema field '+f.name);const t=type(f.value);if(!['scalar','nominal'].includes(present(t).kind))err(f,'Schema fields require logical scalars, optionally nullable; got '+show(t));fields[f.name]=t;});return{kind:'schema',fields};}
  if(n.k==='intersect'){const a=type(n.left),b=type(n.right);if(a.kind!=='schema'||b.kind!=='schema')err(n,'& requires two Schema types');const fields={...a.fields};for(const [name,t]of Object.entries(b.fields!)){if(fields[name]&&!same(fields[name],t))err(n,'Schema conflict '+name+': '+show(fields[name])+' vs '+show(t));fields[name]=t;}return{kind:'schema',fields};}
  if(n.name==='Option'){const inner=type(n.inner);if(!['scalar','nominal','schema'].includes(inner.kind))err(n,'Option requires a logical scalar or Schema');return {kind:'option',inner};}
  if(n.name==='Table'){const inner=type(n.inner);if(inner.kind!=='schema')err(n,'Table requires Schema rows');return{kind:'table',inner};}
  if(n.name==='struct'){const inner=type(n.inner);if(inner.kind!=='scalar')err(n,'newtype requires scalar storage');return{kind:'nominal',inner};}
  if(n.inner)err(n,'Unsupported type constructor '+n.name);
  if(failed.has(n.name))throw new UpstreamTypeUnavailable();
  if(['EpochMillis','DateTimeUtc','DateTimeTz','Rfc3339'].includes(n.name))err(n,n.name+' has been unified into Instant; write Instant instead',{code:'time-semantics'});
  const t=p.types.get(n.name);if(!t)err(n,'Unknown type '+n.name);return t!;
 }
 function variant(n:Node):{type:Type;name:string}|undefined{
  if(n.k!=='ref'||n.path.length!==1)return;
  const parts=n.path[0].split('::'),name=parts.pop()!,t=p.types.get(parts.join('::'));
  if(!t?.codec?.variants)return;
  if(!t.codec.variants.includes(name))err(n,'Unknown enum variant '+name+' on '+show(t)+'; available: '+t.codec.variants.join(', '),{code:'enum-member',reason:'封闭枚举成员必须来自发布的类型定义',suggestion:'使用列出的精确 Type::Variant 符号，保留大小写；不要改成字符串或构造不存在的成员'});
  return {type:t,name};
 }
 function bucketUnit(node:Node):import('./model.ts').BucketUnit {
  const unit=variant(node);
  if(!unit || (unit.type.name!=='BucketUnit' && unit.type.name!=='CalendarUnit'))
   return err(node,'Expected a static BucketUnit variant');
  return unit.name as import('./model.ts').BucketUnit;
 }
 function assign(n:Node,wanted:Type,env:Record<string,Type>={}){const got=infer(n,env);if(!compatible(wanted,got))err(n,'Expected '+show(wanted)+'; got '+show(got),mismatchDetails(wanted,got));}
 function conversionTarget(n:Node):Type {
  const target=n.args[1];
  const type=target?.k==='ref'&&target.path.length===1?p.types.get(target.path[0]):undefined;
  const qTypes=model?.quantityTypes??sharedTypes;
  const isQuant=!!type?.name&&Object.hasOwn(qTypes,type.name);
  if(n.args.length!==2||(!type?.modelLogical&&!isQuant)||!type?.conversionUnit||storage(type).type!=='Float')
   return err(n,'convert! requires a model type that permits conversion to a floating-point quantity');
  return type;
 }
 function checkConversion(n:Node,input:Type,target:Type):Type {
  const source=present(input), unit=source.conversionUnit;
  if(!unit||unit.quantity!==target.conversionUnit!.quantity||!['Int','Float'].includes(storage(source).type))
   return err(n,'Cannot convert '+show(input)+' to '+show(target)+': the model must permit conversion within the same quantity');
  const factor=unit.scale/target.conversionUnit!.scale;
  if(!Number.isFinite(factor)||factor<=0)return err(n,'convert! requires a positive finite conversion factor');
  n.conversionFactor=factor;
  const result=input.kind==='option'?optional(target):target;
  return source.measure&&target.name?{...result,inner:result.kind==='option'?{...result.inner!,measure:{metric:source.measure.metric,quant:target.name}}:undefined,measure:result.kind==='option'?undefined:{metric:source.measure.metric,quant:target.name}}:result;
 }
 function infer(n:Node,env:Record<string,Type>={}):Type{
  if(n.k==='ref'&&n.path.length===2&&['fetched_count','total_count','has_boundary_tie'].includes(n.path[1])){
   const targetType=Object.hasOwn(env,n.path[0])?env[n.path[0]]:p.bindings.get(n.path[0])?.type;
   if(n.path[1]==='has_boundary_tie'){
    if(targetType?.kind==='table')return n.resolvedType=scalar('Bool');
    if(targetType?.kind==='option'&&!Object.hasOwn(env,n.path[0])&&p.bindings.get(n.path[0])?.hasBoundaryTie)return n.resolvedType=scalar('Bool');
    if(targetType?.kind==='viewport')err(n,'has_boundary_tie is only available on top(N) results, not fit_to_view()',{code:'viewport-boundary-tie'});
    if(targetType?.kind==='option')err(n,'has_boundary_tie is only available on Table or top(1) |> into_opt() results',{code:'boundary-tie-context'});
   }else{
    if(targetType?.kind==='table')return n.resolvedType=scalar('Int');
    if(targetType?.kind==='viewport'){
     if(n.path[1]==='total_count')return n.resolvedType=scalar('Int');
     err(n,'fetched_count is unavailable on Viewport; each consuming widget chooses its own viewport budget',{
      code:'viewport-fetched-count',
      reason:'Viewport 代表视口策略，不同组件可按不同预算读取同一查询',
      suggestion:'用 '+n.path[0]+'.total_count 读取背后的精确原始行数'
     });
    }
   }
  }
  if(n.k==='projection')err(n,'$.field requires an input row context; use it in figure settings or map_opt');
  if(n.k==='nav')err(n,'Relation navigation ->'+n.role+' cannot be used as a scalar value',{code:'nav-in-expression',end:n.end,suggestion:'关系导航 ->'+n.role+' 只能写在 connect(...) 或 filter(exists(...)) 中。'});
  if(n.k==='context')err(n,'context! must directly initialize a top-level data declaration');
  if(n.k==='do'){
   const local={...env},names=new Set<string>();
   const pure=(value:Node):void=>{if(['context','query','select','tree'].includes(value.k)||value.k==='call'&&['input','source','table','node','from'].includes(value.name))err(value,'do blocks contain pure calculations; declare acquisition or relation plans in top-level data nodes');for(const item of Object.values(value)){if(Array.isArray(item)){for(const child of item)if(child&&typeof child==='object'&&'k'in child)pure(child);}else if(item&&typeof item==='object'&&'k'in item)pure(item as Node);}};
   pure(n);
   for(const binding of n.bindings){if(names.has(binding.name))err(binding,'Duplicate local binding '+binding.name);const t=infer(binding.value,local);names.add(binding.name);local[binding.name]=t;p.references.push({at:binding.at,path:[binding.name],type:t,rootType:t});}
   return n.resolvedType=infer(n.result,local);
  }
  if(n.k==='field'){const base=infer(n.base,env);if(base.kind==='table'&&['fetched_count','total_count'].includes(n.field))return n.resolvedType=scalar('Int');if(base.kind==='table'&&n.field==='has_boundary_tie')return n.resolvedType=scalar('Bool');if(base.kind==='viewport'){if(n.field==='total_count')return n.resolvedType=scalar('Int');if(n.field==='fetched_count')err(n,'fetched_count is unavailable on Viewport; each consuming widget chooses its own viewport budget',{code:'viewport-fetched-count'});if(n.field==='has_boundary_tie')err(n,'has_boundary_tie is only available on top(N) results, not fit_to_view()',{code:'viewport-boundary-tie'});}if(!['schema','range'].includes(base.kind))err(n,'Cannot access '+n.field+' on '+show(base));return base.fields![n.field];}
  if(n.k==='literal')return scalar(n.literal);
  if(n.k==='array'){
   if(!n.items.length)err(n,'Cannot infer the element type of an empty array');
   const inner=infer(n.items[0],env);
   for(const item of n.items.slice(1)){
    if(!same(inner,infer(item,env)))err(item,'Array elements must have the same type');
   }
   return {kind:'array',inner};
  }
  if(n.k==='object'){const fields:Record<string,Type>=Object.create(null);settle(n.fields,(f:Node)=>{if(Object.hasOwn(fields,f.name))err(f,'Duplicate field '+f.name);fields[f.name]=infer(f.value,env);});return{kind:'schema',fields};}
  if(n.k==='ref'){const v=variant(n);if(v){n.enumVariant=v;n.resolvedType=v.type;return v.type;}const [name,...path]=n.path;let t=env[name]??p.bindings.get(name)?.type;if(!t&&failed.has(name))throw new UpstreamTypeUnavailable();if(!t&&path.length&&env.out)err(n,'Unknown binding '+(n.displayPath??n.path)[0]+' after projection',{code:'projected-scope',reason:'project 后的字段属于新的结果；distinct 后也应通过当前结果名称访问',suggestion:'在 project 之后统一用 $.列名 引用当前结果字段；若需在后续 query! 中继续使用，先声明为顶层 data。'});if(!t){
   const spelling=(n.displayPath??n.path)[0];
   const visible=[...new Set([...Object.keys(env).filter(name=>!/^r\d+$/.test(name)),...[...p.bindings].filter(([,b])=>!b.internal).map(([name])=>name)])].slice(0,8);
   err(n,'Unknown binding '+spelling+(visible.length?'; available bindings: '+visible.join(', '):''),{
    code:'unknown-binding',suggestion:'使用当前查询中通过 from(... as x)、connect(... as y) 或 exists(... as y, ...) 声明的节点名，project 之后用 $.列名。'
   });
  }const rootType=t!;for(const key of path){if(t!.kind==='array'&&typeof key==='number'){t=t!.inner!;continue;}if(t!.kind==='table'&&p.bindings.get(name)?.result?.maxRows===1&&typeof key==='number'){
    const exact=p.bindings.get(name)?.result?.minRows===1;
    err(n,'Cannot access '+key+' on '+show(t!),{code:'table-index',suggestion:exact?'用 '+name+' |> into_one() 取得单行结构。':'用 '+name+' |> into_opt() 取得可选行，再用 map_opt(row, $.field) 选择列。'});
   }if(t!.kind==='table'&&p.bindings.get(name)?.result?.maxRows===1&&t!.inner?.fields?.[key]){
    const exact=p.bindings.get(name)?.result?.minRows===1;
    err(n,'Cannot access '+key+' on '+show(t!),{code:'table-row-access',suggestion:exact?'该表恒为一行。先写 data row = '+name+' |> into_one(); 再读 row.'+key+'。':'该表至多一行。用 map_opt('+name+' |> into_opt(), $.'+key+') 取得可空值。'});
   }if(!['schema','range'].includes(t!.kind))err(n,'Cannot access '+key+' on '+show(t!));const next=t!.fields![key];if(!next)err(n,'Unknown field '+(n.displayPath??n.path).join('.')+'; examples: '+Object.keys(t!.fields!).slice(0,8).join(', '));t=next;}n.resolvedType=t;p.references.push({at:n.at,path:n.displayPath??n.path,type:t!,rootType});return t!;}
  if(n.k==='unary'){
   const type=infer(n.value,env);
   if(n.op==='!'){
    if(!same(present(type),scalar('Bool')))err(n.value,'! requires Bool or Option(Bool); got '+show(type),{code:'boolean-operand'});
   }else{
    if(semantic(type)==='Duration')return type;
    if(!numeric(type))err(n,'Unary minus requires numeric type or Duration');
    calculation(n,type,'Negate');
   }
   return type;
  }
  if(n.k==='binary'){
   const [a,b]=settle([n.left,n.right],(v:Node)=>infer(v,env)),nullable=a.kind==='option'||b.kind==='option';const x=present(a),y=present(b);
   if(['&&','||'].includes(n.op)){
    settle([[n.left,a],[n.right,b]] as [Node,Type][],([operand,type])=>{
     if(!same(present(type),scalar('Bool')))
      err(operand,n.op+' requires Bool or Option(Bool); got '+show(type),{code:'boolean-operand'});
    });
    return nullable?optional(scalar('Bool')):scalar('Bool');
   }
   if(timeType(a)&&timeType(b)&&['==','!=','<','>','<=','>='].includes(n.op)){
    n.instantOperands=true;
    return n.resolvedType=nullable?optional(scalar('Bool')):scalar('Bool');
   }
   if(timeType(a)&&timeType(b)&&n.op==='-'){
    n.instantOperands=true;
    return n.resolvedType=nullable?optional(scalar('Duration')):scalar('Duration');
   }
   if(timeType(a)||timeType(b)){
    const left=timeType(a),right=timeType(b);
    if(left&&semantic(y)==='Duration'&&['+','-'].includes(n.op)||right&&semantic(x)==='Duration'&&n.op==='+')return n.resolvedType=nullable?optional(scalar('Instant')):scalar('Instant');
    if((left&&y.name==='Int'&&['+','-'].includes(n.op))||(right&&x.name==='Int'&&n.op==='+')){
     return err(n,'Instant arithmetic requires Duration (e.g. days(7), hours(24), minutes(30), seconds(60)), not bare Int',{code:'time-semantics',reason:'时刻偏移必须使用带明确时间单位的 Duration，不能直接使用无单位整数毫秒',suggestion:'使用 days(n)、hours(n)、minutes(n)、seconds(n) 或 milliseconds(n)；若要构造最近一段时间的滚动窗口，推荐 rolling_range(ctx.now, days(7))'});
    }
   }
   if(semantic(a)==='Duration'||semantic(b)==='Duration'){
    const bothDuration=semantic(a)==='Duration'&&semantic(b)==='Duration';
    if(bothDuration&&['==','!=','<','>','<=','>='].includes(n.op))return n.resolvedType=nullable?optional(scalar('Bool')):scalar('Bool');
    if(bothDuration&&['+','-'].includes(n.op))return n.resolvedType=nullable?optional(scalar('Duration')):scalar('Duration');
    if(n.op==='*'&&((semantic(a)==='Duration'&&y.name==='Int')||(semantic(b)==='Duration'&&x.name==='Int')))return n.resolvedType=nullable?optional(scalar('Duration')):scalar('Duration');
    if(['+','-','*','/','%'].includes(n.op))return err(n,'Duration permits subtraction, addition, integer scaling (*), and comparison');
   }
   if(['==','!=','<','>','<=','>='].includes(n.op)){calculation(n,a,'Compare');calculation(n,b,'Compare');if(!comparableTypes(x,y,n.op,model))err(n,'Cannot compare '+show(a)+' and '+show(b),{code:'incompatible-comparison',reason:'比较要求兼容的业务类型',suggestion:comparisonSuggestion(a,b)});if(sameQuantityFamily(x,y)&&x.conversionUnit!.scale!==y.conversionUnit!.scale)n.rightScale=y.conversionUnit!.scale/x.conversionUnit!.scale;const t=scalar('Bool');return nullable?optional(t):t;}
   if(!numeric(a)||!numeric(b))err(n,'Arithmetic requires numeric types, got '+show(a)+' and '+show(b));
   const operation:Record<string,string>={'+':'Add','-':'Subtract','*':'Multiply','/':'Divide','%':'Remainder'};calculation(n,a,operation[n.op]);calculation(n,b,operation[n.op]);
   if(n.op==='%'){if(x.kind!=='scalar'||y.kind!=='scalar'||x.name!=='Int'||y.name!=='Int')err(n,'Remainder requires Int operands');return n.resolvedType=optional(scalar('Int'));}
   let t:Type;
   if(x.kind==='nominal'||y.kind==='nominal'){
    if(!metricsCompatible(x,y))return err(n,'Numeric business types require matching metric and unit; got '+show(a)+' '+n.op+' '+show(b));
    if(same(x,y)&&['+','-'].includes(n.op))t=x.measure?x:y;
    else if(same(x,y)&&n.op==='/')t=scalar('Float');
    else if(x.kind==='nominal'&&y.kind==='scalar'&&['*','/'].includes(n.op))t=x;
    else if(x.kind==='scalar'&&y.kind==='nominal'&&n.op==='*')t=y;
    else return err(n,'Numeric business types require compatible units; got '+show(a)+' '+n.op+' '+show(b));
   }else t=scalar(n.op==='/'||x.name==='Float'||y.name==='Float'?'Float':'Int');
   return n.resolvedType=nullable||n.op==='/'?optional(t):t;
  }
  if(n.k==='call'){
   if(n.name==='convert!'){const target=conversionTarget(n);return checkConversion(n,infer(n.args[0],env),target);}
   if(n.name==='time_bucket'){
    const zoned=n.args.length===3;
    if(n.args.length<2||n.args.length>3)err(n,'time_bucket requires an Instant, a static BucketUnit, and an optional TimeZone');
    const input=infer(n.args[0],env),unit=bucketUnit(n.args[1]);
    if(!timeType(input))err(n.args[0],'time_bucket requires an Instant');
    if(zoned){const zone=infer(n.args[2],env);if(zone.kind==='option'||zone.name!=='TimeZone')err(n.args[2],'time_bucket requires a nonnullable TimeZone; obtain it from context! or construct TimeZone explicitly');n.calendarBucketUnit=unit;}else n.utcBucketUnit=unit;
    const result=scalar(isCalendarPart(unit)?'Int':'Instant');
    return n.resolvedType=input.kind==='option'?optional(result):result;
   }
   if(['utc_bucket','calendar_bucket'].includes(n.name)){
    err(n,n.name+' has been removed; use time_bucket(ts, unit) for UTC or time_bucket(ts, unit, zone) for a calendar timezone',{code:'time-semantics'});
   }
   if(Object.hasOwn(calendarFunctions,n.name)&&!(['is_empty','contains'].includes(n.name)&&n.args[0]&&infer(n.args[0],env).kind!=='range')){
    const args=settle(n.args,(a:Node)=>infer(a,env));
    try{const t=calendarFunctions[n.name].check(args);n.calendarFunction=true;return n.resolvedType=t;}catch(error){return err(n,(error as Error).message,{code:'calendar-type',reason:'日历运算要求显式区分日期、瞬时值、时长、时区和区间',suggestion:'按算子要求准备非空的业务类型；用 CalendarUnit/Weekday/DateOverflow 的枚举成员表达规则'});}
   }
   if(n.name==='instant_from_epoch_millis'){
    if(n.args.length!==1)err(n,'instant_from_epoch_millis requires one Int millisecond instant');
    const input=infer(n.args[0],env);
    if(input.kind!=='scalar'||input.name!=='Int')err(n.args[0],'instant_from_epoch_millis requires nonnullable Int');
    return n.resolvedType=scalar('Instant');
   }
   if(['milliseconds','seconds','minutes','hours','days'].includes(n.name)){
    if(n.args.length!==1)err(n,n.name+' requires one Int count');
    const input=infer(n.args[0],env);
    if(input.kind!=='scalar'||input.name!=='Int')err(n.args[0],n.name+' requires nonnullable Int');
    return n.resolvedType=scalar('Duration');
   }
   if(['to_epoch_millis','to_datetime_utc','to_datetime_tz'].includes(n.name)){
    const source=n.args.length>=1?infer(n.args[0],env):undefined;
    if(source&&present(source).name==='LocalDate'){
     err(n,n.name+' has been removed; LocalDate needs a TimeZone to determine an Instant boundary',{
      code:'time-semantics',
      reason:'LocalDate 只表示日历日期。确定日期边界对应的时刻需要业务时区。',
      suggestion:'使用 day_range(date, ctx.tz) 直接构造当地自然日 TimeRange，或用 at_time(date, "06:30", ctx.tz) 构造日内时刻'
     });
    }
    err(n,n.name+' has been removed; Instant unifies time encodings automatically (use Instant("...") or instant_from_epoch_millis(ms) to parse literals)',{code:'time-semantics'});
   }
   if(p.host?.functions[n.name]){
    try{return n.resolvedType=p.host.functions[n.name].check(settle(n.args,(a:Node)=>infer(a,env)),n.args.map((a:Node)=>{try{return constant(a);}catch{return undefined;}}));}catch(e){return err(n,(e as Error).message);}
   }
   if(n.name==='lookup'){
    if(n.args.length===2)n.args[1]=configObject(n.args[1]);
    if(n.args.length!==2||n.args[1].k!=='array'||!n.args[1].items.length)err(n,'lookup requires a value and a nonempty static [{value, label}] table');
    const input=present(infer(n.args[0],env));let output:Type|undefined;const keys=new Set<string>();
    for(const entry of n.args[1].items){
     if(entry.k!=='object'||entry.fields.length!==2||!entry.fields.some((f:Node)=>f.name==='value')||!entry.fields.some((f:Node)=>f.name==='label'))err(entry,'lookup entries require exactly value and label');
     const key=entry.fields.find((f:Node)=>f.name==='value').value,label=entry.fields.find((f:Node)=>f.name==='label').value;
     const constant=(v:Node):boolean=>!!variant(v)||v.k==='literal'&&v.value!==null||v.k==='unary'&&v.op==='-'&&v.value.k==='literal'&&typeof v.value.value==='number'||v.k==='call'&&p.types.get(v.name)?.kind==='nominal'&&v.args.length===1&&constant(v.args[0]);
     if(!constant(key)||!constant(label))err(entry,'lookup keys and labels must be static scalar constants');
     const kt=infer(key),lt=infer(label);if(!same(input,kt))err(key,'lookup key type must match '+show(input));
     if(!['scalar','nominal'].includes(lt.kind))err(label,'lookup label must be a logical scalar');
     if(output&&!same(output,lt))err(label,'lookup labels must have the same type');output=lt;
     const identity=(v:Node):string=>v.enumVariant?JSON.stringify(v.enumVariant.name):v.k==='literal'?JSON.stringify(v.value):v.k==='unary'?JSON.stringify(-v.value.value):identity(v.args[0]);
     const id=identity(key);if(keys.has(id))err(key,'Duplicate lookup key');keys.add(id);
    }
    return optional(output!);
   }
   if(['in_subnet','not_in_subnet'].includes(n.name)){
    if(n.args.length!==2)err(n,n.name+' requires address and canonical subnet Strings');
    const types=n.args.map((a:Node)=>infer(a,env));
    if(types.some((t:Type)=>present(t).kind!=='scalar'||present(t).name!=='String'))err(n,'IPv4 operations require String operands');
    return n.resolvedType=optional(scalar('Bool'));
   }
   if(['contains','not_contains','starts_with','ends_with','contains_exact','starts_with_exact','ends_with_exact'].includes(n.name)){
    if(n.args.length!==2)err(n,n.name+' requires two String operands');
    const ts=n.args.map((a:Node)=>infer(a,env)),first=present(ts[0]),second=present(ts[1]);
    const stringLike=(t:Type)=>t.kind==='scalar'&&t.name==='String'||t.kind==='nominal'&&!t.codec?.variants&&t.inner?.kind==='scalar'&&t.inner.name==='String';
    if(!stringLike(first)||second.kind!=='scalar'||second.name!=='String')err(n,n.name+' requires String operands');
    return n.resolvedType=ts.some((t:Type)=>t.kind==='option')?optional(scalar('Bool')):scalar('Bool');
   }
   if(['difference','ratio','growth_rate'].includes(n.name)){
    if(n.args.length!==2)err(n,n.name+' requires two compatible numeric operands');
    const a=infer(n.args[0],env),b=infer(n.args[1],env),x=present(a),y=present(b);
    const ratioFamily=n.name==='ratio'&&sameQuantityFamily(x,y);
    if(!numeric(a)||!numeric(b)||(!ratioFamily&&(!metricsCompatible(x,y)||!same(x,y)&&!(x.kind==='scalar'&&y.kind==='scalar'))))err(n,n.name+' requires compatible numeric business types');
    const operation=n.name==='difference'?'Difference':n.name==='ratio'?'Ratio':'GrowthRate';calculation(n,a,operation);calculation(n,b,operation);
    if(ratioFamily&&x.conversionUnit!.scale!==y.conversionUnit!.scale)n.rightScale=y.conversionUnit!.scale/x.conversionUnit!.scale;
    const result=n.name==='difference'?x.kind==='nominal'?(x.measure?x:y):scalar(x.name==='Float'||y.name==='Float'?'Float':'Int'):sharedTypes.Ratio;
    return n.resolvedType=n.name!=='difference'||a.kind==='option'||b.kind==='option'?optional(result):result;
   }
   if(n.name==='into_opt'&&n.args.length===1){
    const [source]=n.args;
    const input=infer(source,env);
    const table=source.k==='ref'&&source.path.length===1&&!Object.hasOwn(env,source.path[0])?p.bindings.get(source.path[0]):undefined;
    if(input.kind==='option'&&input.inner?.kind==='schema'){
     const name=expressionHint(source)??'prepared';
     err(n,'into_opt input is already an optional row',{code:'plan-operator-context',reason:name+': '+show(input)+' 已经是可选单行结果，无需再次取首行',suggestion:'直接引用 '+name+'；读取列用 map_opt('+name+', $.field)，或在 tree! 中用 if let Some(row) 解构'});
    }
    if(!table||table.pivot||input.kind!=='table'||input.inner?.kind!=='schema')err(n,'into_opt requires a bound Table(Schema)');
    requireOptionalRowBound(n,table!.result?.maxRows);
    return n.resolvedType=optional(input.inner!);
   }
   if(n.name==='into_one'&&n.args.length===1){
    const [source]=n.args;
    const input=infer(source,env);
    const table=source.k==='ref'&&source.path.length===1&&!Object.hasOwn(env,source.path[0])?p.bindings.get(source.path[0]):undefined;
    if(input.kind==='schema'){
     const name=expressionHint(source)??'prepared';
     err(n,'into_one input is already a single row',{code:'plan-operator-context',reason:name+': '+show(input)+' 已经是单行结果，无需再次解包',suggestion:'直接通过 '+name+'.字段 读取列'});
    }
    if(!table||table.pivot||input.kind!=='table'||input.inner?.kind!=='schema')err(n,'into_one requires a bound Table(Schema)');
    requireSingleRowBound(n,table!.result?.minRows,table!.result?.maxRows);
    return n.resolvedType=input.inner!;
   }
   if(n.name==='map_opt'){
    if(n.args.length!==2||n.args[1].k!=='projection')err(n,'map_opt requires an optional row and $.field');
    const input=infer(n.args[0],env),projection=n.args[1];
    if(input.kind!=='option'||input.inner?.kind!=='schema')err(n,'map_opt requires Option(Schema); got '+show(input),{code:'optional-row',reason:'map_opt 消费可选的单行结果，不消费表或普通标量',suggestion:'整表聚合等已证明至多一行的查询可直接在末尾接 into_opt()。若要从多行选首行，用 order_by(...) |> top(1) |> into_opt()，再用 $.field 选择字段。'});
    const field=checkedProjection(projection,input.inner!);
    return n.resolvedType=optional(field);
   }
   if(['is_some','is_none'].includes(n.name)){if(n.args.length!==1||infer(n.args[0],env).kind!=='option')err(n,n.name+' requires Option(T)');return scalar('Bool');}
   if(n.name==='round'){if(n.args.length<1||n.args.length>2)err(n,'round requires a number and optional precision 0..15');const t=infer(n.args[0],env);if(!numeric(t))err(n,'round requires numeric input');calculation(n,t,'Round');if(n.args[1]&&(n.args[1].k!=='literal'||!Number.isInteger(n.args[1].value)||n.args[1].value<0||n.args[1].value>15))err(n,'round precision must be a static integer 0..15');const output=present(t).kind==='nominal'?present(t):scalar('Float');return n.resolvedType=t.kind==='option'?optional(output):output;}
   if(n.name==='deny_none')err(n,'deny_none is only allowed at the outermost level of a project field');
   if(n.name==='concat'){if(!n.args.length)err(n,'concat requires at least one String');const types=n.args.map((a:Node)=>infer(a,env));if(types.some((t:Type)=>present(t).name!=='String'))err(n,'concat requires String arguments');return types.some((t:Type)=>t.kind==='option')?optional(scalar('String')):scalar('String');}
   if(n.name==='case_when'){if(n.args.length!==3)err(n,'case_when requires condition, then value and else value');bool(n.args[0],infer(n.args[0],env));const a=infer(n.args[1],env),b=infer(n.args[2],env);if(!same(present(a),present(b))||!metricsCompatible(present(a),present(b)))err(n,'case_when branches require the same type');const base=present(a).measure?a:present(b).measure?b:a;return a.kind==='option'||b.kind==='option'?optional(present(base)):base;}
   if(n.name==='input')err(n,'input() requires an explicitly typed declaration: data request: Params = input();');
   if(n.name==='or'){
    const [left,right]=n.args;
    const first=infer(left,env),fallback=infer(right,env);
    if(first.kind!=='option')err(left,'or requires Option(T); got '+show(first));
    if(fallback.kind!=='option'||!same(first,fallback)||!metricsCompatible(present(first),present(fallback)))err(right,'or fallback requires '+show(first)+'; got '+show(fallback),{
     suggestion:same(present(first),fallback)?'使用 unwrap_or 传入非空默认值。':undefined
    });
    return first;
   }
   if(n.name==='unwrap_or'){
    if(n.args.length!==2)err(n,'unwrap_or requires a value and a fallback');
    const a=infer(n.args[0],env),b=infer(n.args[1],env);
    if(a.kind!=='option'||!compatible(a.inner!,b)||!metricsCompatible(a.inner!,b)){
     const value=expressionHint(n.args[0]),fallback=expressionHint(n.args[1]);
     const types='第一个参数 '+(value??'（表达式）')+': '+show(a)+'；默认值 '+(fallback??'（表达式）')+': '+show(b);
     err(n,'unwrap_or requires Option(T) and T; got '+show(a)+' and '+show(b),{code:'unwrap_or-types',reason:types+'。'+(a.kind!=='option'?'第一个参数已经是非空值':'默认值必须是与可空值兼容的非空类型'),suggestion:a.kind!=='option'?'仅将此调用替换为 '+(value??'第一个参数')+'；保留其他可空值的兜底':'提供同一业务类型的非空默认值；若需要丢弃空值行，改在投影字段最外层使用 deny_none'});
    }
    return a.inner!;
   }
   if(n.name==='is_empty'){if(n.args.length!==1||infer(n.args[0],env).kind!=='table')err(n,'is_empty requires a table');return scalar('Bool');}
   const t=p.types.get(n.name);
   if(t?.kind==='scalar'&&semantic(t)==='Duration')err(n,'Construct Duration using milliseconds(n), seconds(n), minutes(n), hours(n), or days(n)');
   if(t?.kind==='scalar'&&['Instant','LocalDate','TimeZone'].includes(semantic(t)??'')){
    if(n.args.length!==1)err(n,'Time constructor requires one String value');
    const input=infer(n.args[0],env);
    if(semantic(t)==='Instant'&&input.kind==='scalar'&&input.name==='Int')err(n,'Instant("...") requires an ISO-8601 string with an explicit UTC offset; use instant_from_epoch_millis(ms) for integer milliseconds',{code:'time-semantics'});
    if(input.kind!=='scalar'||input.name!=='String')err(n,'Time constructor requires a String representation');
    return n.resolvedType=t;
   }
   if(t?.kind==='nominal'&&n.args.length===1){
    if(t.codec?.variants)err(n,'Use a static enum variant: '+n.name+'::Variant');
    else assign(n.args[0],t.inner!,env);return t;
   }
   if(n.name==='pivot')err(n,'pivot requires a remote query pipeline',{
    code:'plan-operator-context',
    reason:'pivot 消费远端计划中已投影的行。',
    suggestion:'在 query! 内写 rows |> pivot({...})。用 dari_kg_info 点读 ops::pivot 查看完整参数。'
   });
   if(['into_opt','into_one','fit_to_view','count','truncate','nth','top','filter','project','order_by','group_by','distinct','from','join','union','union_all','intersect','except'].includes(n.name)){
    err(n,n.name+' requires a query pipeline context',{code:'plan-operator-context',reason:n.name+' 是关系计划算子，不是顶层标量函数',suggestion:n.name==='into_opt'?'在原查询的末尾对已证明至多一行的表使用 into_opt()。若要从多行中选首行，先按业务口径 order_by(...) |> top(1)。':n.name==='into_one'?'在原查询的末尾对已证明恒为一行的表使用 into_one()（例如 group_by({}) |> project({...}) |> into_one()）。':n.name==='fit_to_view'?'在 query! 管道末尾对已排序的查询使用 |> fit_to_view()，交给 Table 或图表组件按视口自动适配展示（Answer 表格前 10 条、Report 表格前 20 条、图表前 100 条）。':n.name==='count'?'在 query! 块内对查询管道使用 |> count()，或在 project({...}) 内使用 count()。':'在 query! 块内组合模型查询计划。'});
   }
   const matches=[...p.types].filter(([name,t])=>name.endsWith('::'+n.name)&&t.kind==='nominal'&&!t.codec?.variants);
   if(matches.length===1&&n.args.length===1)err(n,'Unknown constructor '+n.name,{
    code:'constructor-namespace',end:n.end,suggestion:'模型发布的同名构造器为 '+matches[0][0]+'(...)。'
   });
   err(n,'Unknown built-in '+n.name+'; arbitrary function execution is unavailable');
  }
  return err(n,'Unsupported expression '+n.k);
 }
 const fieldsOf=(n:Node)=>{if(n.k!=='object')err(n,'Expected named projection');return n.fields as Node[];};
 function requireOptionalRowBound(step:Node,maxRows:number|undefined):void{

  if(maxRows===undefined||maxRows>1)err(step,'into_opt requires a proven result bound <= 1',{
   code:'optional-row-bound',end:step.end,
   reason:maxRows===undefined?'输入表尚未证明行数上界':'输入表的行数上界为 '+maxRows,
   suggestion:'若要按业务排序选一行，先用 order_by(...) |> top(1)。若要汇总完整输入，可用空键分组和聚合投影。'
  });
 }
 function requireSingleRowBound(step:Node,minRows:number|undefined,maxRows:number|undefined):void{
  if(minRows===1&&maxRows===1)return;
  if(maxRows===1)err(step,'into_one requires a proven exact bound 1..=1; got 0..=1',{
   code:'exact-row-bound',end:step.end,
   reason:'该查询虽然至多返回 1 行，但未证明恒返回 1 行（例如 top(1)、nth(k)、含 HAVING filter 或 deny_none(avg(...)) 在空表或未命中时可能返回 0 行）',
   suggestion:'对可能为空的单行查询请改用 into_opt()，再用 map_opt(..., $.字段) 或 if let Some(...) 处理空值。'
  });
  err(step,'into_one requires a proven exact bound 1..=1',{
   code:'exact-row-bound',end:step.end,
   reason:maxRows===undefined?'输入表尚未证明恒为 1 行':'输入表的行数证明范围为 '+(minRows??0)+'..='+maxRows,
   suggestion:'全表汇总可用 group_by({}) |> project({...}) |> into_one()（单值计数可直接用 |> count()）；按口径选取至多一行请用 order_by(...) |> top(1) |> into_opt()。'
  });
 }
 function hasAggregate(n:Node):boolean{return n.k==='unary'&&hasAggregate(n.value)||n.k==='call'&&(aggregateNames.has(n.name)||n.args.some(hasAggregate))||n.k==='binary'&&(hasAggregate(n.left)||hasAggregate(n.right));}
 function visitEditorRefs(nodes:Node[],observe:(ref:Node)=>void):void{
  for(const node of nodes){
   if(node.k==='ref')observe(node);
   else if(node.k==='call')visitEditorRefs(node.args,observe);
   else if(node.k==='object')visitEditorRefs(node.fields.map((field:Node)=>field.value),observe);
   else if(node.k==='array')visitEditorRefs(node.items,observe);
   else if(node.k==='binary')visitEditorRefs([node.left,node.right],observe);
   else if(node.k==='unary')visitEditorRefs([node.value],observe);
  }
 }
 function nullPolicy(value:Node):Node|undefined {
  if(value.k!=='call'||!['allow_none','deny_none'].includes(value.name))return;
  if(value.args.length!==1)err(value,value.name+' requires one argument');
  return value.args[0];
 }
 function expandIdentityGroups(query:Node):Node {
  if(query.input)return query;
  const index=query.steps.findIndex((step:Node)=>step.name==='group_by');
  if(index<0||query.steps.slice(0,index).some((s:Node)=>s.name==='project'))return query;
  const group=query.steps[index],spec=group.args[0];
  if(group.args.length!==1)return err(group,'group_by requires a node or a key record');
  if(nullPolicy(spec)?.k==='object'){
   const record={k:'object',at:spec.at,fields:[{k:'field',name:'',at:spec.at,value:spec}]};
   const steps=[...query.steps];
   steps[index]={...group,args:[record]};
   return {...query,steps};
  }
  const shorthand=spec.k!=='object';
  const entries:Node[]=shorthand?[{name:'',value:spec,at:spec.at}]:spec.fields;
  const dimensions:Node[]=[];
  type IdentitySource=Pick<DatasetSymbol,'symbol'|'identityKeys'|'identityAttributes'|'grainKeys'> & Partial<Pick<DatasetSymbol,'members'>>;
  const identities=new Map<string,{ref:Node;dataset:IdentitySource;deny:boolean}>();
  const pair=query.start.name==='pair';
  const before:Node[]=query.steps.slice(0,index);
  const presence=new Map<string,boolean>();
  if(pair)for(const arg of query.start.args)presence.set(arg.path[0],false);
  else if(query.start.k==='ref')presence.set(query.start.path[0],false);
  for(const edge of before){
   if(edge.name!=='connect')continue;
   const [relation,a,b]=edge.args;
   const [from,to]=presence.has(a.path[0])?[a,b]:[b,a];
   presence.set(to.path[0],relation.name==='allow_none');
  }
  const names=new Set<string>();
  for(const field of entries){
   if(names.has(field.name))err(field,'Duplicate group key '+field.name);
   names.add(field.name);
   const ref=nullPolicy(field.value)??field.value;
   const binding=ref.k==='ref'&&ref.path.length===1&&query.bindings.find((b:Node)=>b.name===ref.path[0]);
   if(!binding){
    if(shorthand)err(spec,'group_by requires a bound node or a named key record');
    dimensions.push(field);continue;
   }
   const symbol=binding.value.args[0].path[0];
   const union=model!.abstractDatasetUnions?.get(symbol);
   const groupKeys=datasetKeys(union);
   const dataset=union&&groupKeys?.length?{
    symbol,identityKeys:groupKeys,identityAttributes:groupKeys===union.identityKeys?union.members!.flatMap(member=>member.fields.map(([key])=>key)):union.subjectAttributes??[]
   }:findDataset(model!,symbol);
   if(!dataset)return err(ref,'This source has no published entity identity. Group by named dimensions.');
   if(!presence.has(binding.name))return err(ref,'Identity must belong to a node in the input plan');
   const optional=presence.get(binding.name);
   if(optional&&ref===field.value)return err(ref,'Optional identity requires allow_none or deny_none',{
    code:'identity-null-policy',end:ref.end,
    reason:'可选关联可能没有匹配身份。',suggestion:'保留空身份组用 allow_none('+expressionHint(ref)+')，排除未匹配行用 deny_none('+expressionHint(ref)+')。'
   });
   identities.set(field.name,{ref,dataset,deny:!!optional&&field.value.name==='deny_none'});
  }
  if(!identities.size)return query;
  const project=query.steps[index+1],record=project?.args[0];
  if(project?.name!=='project'||record?.k!=='object')return err(group,'group_by requires a following project with named columns');
  const values=[...identities.values()];
  const shorthandRef=identities.get('')?.ref;
  const shorthandName=shorthandRef&&(shorthandRef.displayPath??shorthandRef.path)[0];
  // Graph measures and paired populations use the model's native identity operation.
  const native=pair||(!query.implicitGroup&&!dimensions.length&&!values.some(i=>presence.get(i.ref.path[0]))&&
   !query.bindings.some((b:Node)=>b.value.unionSource)&&!record.fields.some((f:Node)=>hasAggregate(f.value))&&
   (values.some(i=>!i.dataset.identityKeys?.length)||record.fields.some((f:Node)=>{
    const v=f.value;
    return v.k==='ref'&&values.some(i=>i.ref.path[0]===v.path[0]&&i.dataset.members?.[v.path[1]]?.kind==='measure');
   })));
  if(pair&&(dimensions.length||values.some(i=>presence.get(i.ref.path[0]))))
   return err(group,'pair requires only the two population identities');
  const keys=new Map<string,Node>();
  const addKey=(identity:typeof values[number],member:string,location:Node):string=>{
   const path=[identity.ref.path[0],member],id=path.join('.');
   const existing=keys.get(id);
   if(existing)return existing.name;
   let name='identity_key_'+keys.size;
   while(names.has(name))name+='_';
   const ref={...location,k:'ref',path};
   const required=identity.deny&&identity.dataset.identityKeys!.includes(member);
   const value=required?{k:'call',name:'deny_none',args:[ref],at:location.at,end:location.end}:ref;
   keys.set(id,{k:'field',name,value,at:location.at,end:location.end});
   return name;
  };
  if(!native)for(const identity of values){
   if(!identity.dataset.identityKeys?.length)return err(identity.ref,'Model identity keys are unavailable for explicit aggregation',{
    code:'identity-aggregate-key',end:identity.ref.end,reason:'模型未发布可完整投影的身份键。'
   });
   for(const member of identity.dataset.identityKeys)addKey(identity,member,identity.ref);
  }
  // A coarser identity must determine both the join key and its guard.
  // Model group identities can be coarser than the source grain.
  const determined=new Map(values.map(identity=>[identity.ref.path[0],identity]));
  const edges=before.filter(step=>step.name==='connect');
  if(!native)for(let pass=0;pass<edges.length;pass++){
   const size=determined.size;
   for(const edge of edges){
    const [rel,a,b]=edge.args;
    const symbol=(nullPolicy(rel)??rel).path?.[0];
    const declared=model!.relations?.[symbol];
    const endpoint=(ref:Node)=>{
     const symbol=query.bindings.find((b:Node)=>b.name===ref.path[0])?.value.args[0]?.path?.[0];
     return symbol&&findDataset(model!,symbol);
    };
    const left=endpoint(a),right=endpoint(b);
    const relation=declared&&left&&right&&relationForEndpoints(model!,declared,left.id,right.id);
    if(!relation)continue;
    const forward=determined.has(a.path[0]);
    const [from,to]=forward?[a,b]:[b,a];
    const source=determined.get(from.path[0]);
    if(!source||determined.has(to.path[0]))continue;
    const keys=source.dataset.grainKeys;
    const stable=forward?relation.fromIdentityDeterminesJoin:relation.toIdentityDeterminesJoin;
    if(!stable&&(!keys?.length||!keys.every(k=>source.dataset.identityKeys?.includes(k))))continue;
    const cardinality=forward?relation.toCardinality:relation.fromCardinality;
    if(cardinality!=='One'&&cardinality!=='Optional')continue;
    const dataset=forward?right:left;
    if(dataset?.identityKeys?.length)determined.set(to.path[0],{ref:to,dataset,deny:false});
   }
   if(size===determined.size)break;
  }
  const groupSources=new Map([...identities].map(([name,i])=>[name,i.ref.path[0]]));
  if(shorthandRef)groupSources.set(shorthandName,shorthandRef.path[0]);
  // Resolve group aliases only inside aggregate operands. A plain output
  // reference must still be a key or an identity-determined attribute.
  const aggregateInput=(v:Node,inside=false):Node=>{
   if(inside&&v.k==='ref'&&v.path[0]==='out'){
    const source=groupSources.get(v.path.length===3?v.path[1]:'');
    if(source&&[2,3].includes(v.path.length))return {...v,path:[source,v.path.at(-1)]};
    if(query.implicitGroup&&v.path.length===2&&!names.has(v.path[1]))return v;
    return err(v,'Aggregate input requires an unambiguous source member',{
     code:'aggregate-source',end:v.end,reason:'该分组引用无法确定聚合前的来源列。',
     suggestion:'在聚合参数中用分组前的节点名引用成员。'
    });
   }
   if(v.k==='call'){
    const aggregate=inside||aggregateNames.has(v.name);
    return {...v,args:v.args.map((arg:Node)=>aggregateInput(arg,aggregate))};
   }
   if(v.k==='binary')return {...v,left:aggregateInput(v.left,inside),right:aggregateInput(v.right,inside)};
   if(v.k==='unary')return {...v,value:aggregateInput(v.value,inside)};
   return v;
  };
  const fields=settle(record.fields,(field:Node)=>{
   const value=nullPolicy(field.value)??field.value;
   if(value.k!=='ref')return {...field,value:aggregateInput(field.value)};
   const grouped=value.path[0]==='out';
   const identity=grouped?identities.get(shorthand?'':value.path[1]):determined.get(value.path[0]);
   if(!identity)return field;
   const {dataset}=identity;
   const namedIdentity=grouped&&!shorthand&&value.path.length===2;
   if(namedIdentity&&dataset.identityKeys?.length!==1)return err(value,'Grouped identity requires an explicit member',{
    code:'identity-projection',end:value.end,reason:dataset.symbol+' 没有单列身份键。',
    suggestion:dataset.identityKeys?.length?'分别投影身份键 '+dataset.identityKeys.map(key=>expressionHint(value)+'.'+key).join('、'):'通过 info 查看可投影的身份属性。'
   });
   const qualified=grouped&&shorthand&&value.path.length===3&&value.path[1]===shorthandName;
   if(!namedIdentity&&!qualified&&value.path.length!==(grouped&&!shorthand?3:2)){
    const [,alias,member]=value.path;
    const related=grouped&&shorthand&&value.path.length===3&&!native
     ?[...determined.values()].find(({ref})=>ref.path[0]!==identity.ref.path[0]&&
      displayBinding(ref)===alias)
     :undefined;
    const knownMember=related?.dataset.members&&Object.hasOwn(related.dataset.members,member)&&
     (related.dataset.identityKeys?.includes(member)||related.dataset.identityAttributes?.includes(member));
    return err(value,'Select a member of the grouped identity',{
     code:'identity-projection',end:value.end,expression:expressionHint(value),
     ...(knownMember?{
      reason:alias+' 是当前查询中独立关联的节点。'+member+' 由分组身份确定。',
      suggestion:'直接使用 '+alias+'.'+member+' 投影该关联节点的成员。'
     }:{})
    });
   }
   const member=namedIdentity?dataset.identityKeys![0]:value.path.at(-1);
   if(dataset.members&&!Object.hasOwn(dataset.members,member))return err(value,'Unknown model member '+expressionHint(value)+' on '+dataset.symbol,{
    code:'unknown-model-member',end:value.end,suggestion:'用 info 查看 '+dataset.symbol+' 的成员名。'
   });
   if(!native&&!dataset.identityKeys!.includes(member)&&!dataset.identityAttributes?.includes(member))
    return err(value,'Identity of '+dataset.symbol+' does not determine '+member,{
     code:'identity-attribute',end:value.end,
     reason:'同一身份下该成员可能有多个值。将它加入分组键可能拆分原有分组。'
    });
   const ref={...value,path:native?[identity.ref.path[0],member]:['out',addKey(identity,member,value)]};
   return {...field,value:value===field.value?ref:{...field.value,args:[ref]}};
  });
  const groups=native?values.map(({ref})=>({...group,name:'identity_group',args:[ref],internal:true}))
   :[{...group,args:[{...record,fields:[...keys.values(),...dimensions]}]}];
  return {...query,steps:[...before,...groups,{...project,args:[{...record,fields}]},...query.steps.slice(index+2)]};
 }
 function expandSelectedGroup(origin:Node,group:Node,project:Node,selections:Map<string,Selection>):Node[]{
  const {groupOrigin,...key}=group;
  const query=expandIdentityGroups({...origin,steps:[...origin.steps,key,project],implicitGroup:true});
  const [expanded,output]=query.steps.slice(origin.steps.length);
  const record=expanded.args[0];
  if(record.k!=='object')return err(record,'Expected an identity or a key record');
  const fields=dimensionGroupKeys(query,record.fields,output);
  const steps=[{...expanded,args:[{...record,fields}]},output];
  visitEditorRefs(steps,value=>{
   const selection=selections.get(value.path[0]);
   if(!selection)return;
   if(value.path.length!==2)return err(value,'Select a member of the grouped identity',{
    code:'identity-projection',end:value.end,expression:expressionHint(value)
   });
   value.path=['out',selectMember(selection,value)];
  });
  return steps;
 }
 function dimensionGroupKeys(query:Node, keys:Node[],project:Node):Node[] {
  const datasets=new Map<string,DatasetSymbol>();
  for(const binding of query.bindings){
   const symbol=binding.value.args?.[0]?.path?.[0];
   const dataset=symbol&&findDataset(model!,symbol);
   if(dataset)datasets.set(binding.name,dataset);
  }
  const policies=['allow_none','deny_none'];
  const member=(value:Node):Node|undefined=>{
   const ref=value.k==='call'&&policies.includes(value.name)?value.args[0]:value;
   return ref?.k==='ref'&&ref.path.length===2?ref:undefined;
  };
  const paths=new Map<string,string>();
  const used=new Set<string>();
  for(const field of keys){
   if(used.has(field.name))err(field,'Duplicate group key '+field.name);
   used.add(field.name);
  }
  const ambiguous=new Set<string>();
  const flat=new Set<string>();
  const explicit=new Set<Node>();
  const fields=keys.flatMap(field=>{
   const value=field.value;
   const wrapped=value.k==='call'&&policies.includes(value.name);
   const record=wrapped?value.args[0]:value;
   if(record?.k!=='object')return [field];
   const parts:Node[]=record.fields;
   const refs=parts.map(part=>member(part.value));
   const first=refs[0]?.path[0];
   const dataset=typeof first==='string'?datasets.get(first):undefined;
   const dimension=dataset?.dimensions?.find(d=>d.keys.length===parts.length&&
    d.keys.every(key=>refs.some(ref=>ref&&ref.path[0]===first&&ref.path[1]===key)));
   if(!dimension||parts.some(part=>part.value.k!=='ref')){
    if(wrapped&&parts.length>1)return err(record,'Group key record inside '+value.name+' must match a single published composite dimension',{
     code:'dimension-key',reason:value.name+'({...}) 仅用于模型发布的单一复合维度，不能把多个普通分组列打包进同一个对象。',
     suggestion:'多列普通分组请平铺写出并分别处理可空性，例如 group_by({a: allow_none(node.a), b: node.b})。'
    });
    return err(record,'Group key record must match a published dimension',{
     code:'dimension-key',reason:'分组键对象须完整匹配同一个数据集发布的复合维度；普通多列分组无需套用嵌套对象。',
     suggestion:'普通多列分组请平铺写 group_by({k1: node.col1, k2: node.col2})；单列可空分组写 group_by({field: allow_none(node.field)}) 或 group_by(allow_none(node.field))；复合维度键请用 dari_kg_info 查看完整键。'
    });
   }
   if(wrapped&&value.args.length!==1)return err(value,value.name+' requires one key record');
   if(dimension.nullable_keys.length&&!wrapped)return err(value,'Nullable dimension '+dimension.name+' requires allow_none or deny_none',{
    code:'dimension-null-policy',suggestion:'将完整键写入 allow_none({...}) 或 deny_none({...})。'
   });
   const missing=parts.filter(part=>dimension.nullable_keys.includes(part.value.path[1])).map(part=>part.value);
   const names=new Set<string>();
   return parts.map(part=>{
    if(names.has(part.name))return err(part,'Duplicate dimension member '+part.name);
    names.add(part.name);
    if(field.name){
     if(flat.has(part.name))ambiguous.add(part.name);
     flat.add(part.name);
     let name=part.name;
     while(used.has(name))name='dimension_'+name;
     used.add(name);
     paths.set(field.name+'.'+part.name,name);
     part={...part,name};
    }
    const ref=part.value;
    explicit.add(ref);
    const isNullable=dimension.nullable_keys.includes(ref.path[1]);
    if(value.name==='allow_none'&&missing.some(key=>key!==ref))
     return {...part,value:{...ref,k:'call',name:'dimension_null_key',dimensionNullKey:true,args:[ref,...missing.filter(key=>key!==ref)]}};
    if(wrapped&&value.name!=='allow_none'&&isNullable)
     return {...part,value:{...ref,k:'call',name:'deny_none',args:[ref]}};
    return part;
   });
  });
  if(paths.size)visitEditorRefs([project],ref=>{
   if(ref.path[0]!=='out')return;
   if(ref.path.length===2&&ambiguous.has(ref.path[1])&&!keys.some(key=>key.name===ref.path[1]))
    err(ref,'Ambiguous dimension member '+ref.path[1]+'. Qualify it with its group key.');
   if(ref.path.length!==3)return;
   const column=paths.get(ref.path.slice(1).join('.'));
   if(column)ref.path=['out',column];
  });
  for(const field of fields){
   const ref=member(field.value);
   if(!ref||explicit.has(ref))continue;
   const [alias,key]=ref.path;
   const dimensions=datasets.get(alias)?.dimensions??[];
   const candidates=dimensions.filter(d=>d.keys.length>1&&d.keys.includes(key));
   if(!candidates.length||dimensions.some(d=>d.keys.length===1&&d.keys[0]===key))continue;
   const complete=candidates.find(d=>d.keys.every(part=>fields.some(f=>{
    const other=member(f.value);
    return other!==undefined&&other.path[0]===alias&&other.path[1]===part;
   })));
   if(!complete)return err(field.value,'Incomplete grouping dimension for '+expressionHint(ref),{
    code:'dimension-key',end:field.value.end,
    reason:'该成员属于复合维度 '+candidates.map(d=>d.name+' ['+d.keys.join(', ')+']').join('、')+'。',
    suggestion:'在 group_by 中声明完整键。可空维度用 allow_none({...}) 保留空组，或用 deny_none({...}) 排除未匹配行。'
   });
   if(complete.nullable_keys.includes(key)&&!(field.value.k==='call'&&field.value.name==='deny_none')){
    const parts=complete.keys.map(part=>{
     const item=fields.find(f=>{
      const other=member(f.value);
      return other && other.path[0]===alias && other.path[1]===part;
     })!;
     return item.name+': '+expressionHint(member(item.value)!);
    });
    const record='{'+parts.join(', ')+'}';
    return err(field.value,'Nullable dimension '+complete.name+' requires allow_none or deny_none',{
     code:'dimension-null-policy',end:field.value.end,
     reason:'复合键已齐全，分组时需要显式处理未匹配的身份。',
     suggestion:'排除未匹配行用 '+complete.name+': deny_none('+record+')，保留空组用 '+complete.name+': allow_none('+record+')。'
    });
   }
  }
  return fields;
 }
 function synthesizeUnionDataset(union:UnionSet,selected:NonNullable<UnionSet['members']>,targetModel:ModelPort):DatasetSymbol {
  const sources=new Map(Object.values(targetModel.datasets).map(ds=>[ds.id,ds]));
  const mappings=selected.map(m=>new Map(m.fields));
  const members:DatasetSymbol['members']=Object.create(null);
  const allCaps={projectable:true,groupable:true,orderable:true,filters:['Eq','Ne','Lt','Le','Gt','Ge','Contains','NotContains','StartsWith','EndsWith','ContainsExact','StartsWithExact','EndsWithExact','InSubnet','NotInSubnet'] as const};
  const declaredDims=targetModel.castTargets?.get(union.rowType??'')?.dimensions;
  const dimList=declaredDims??[...new Set(selected.flatMap(m=>m.fields.map(([k])=>k)))].map(name=>({name,type_name:''}));
  for(const {name,type_name:typeName} of dimList){
   const sourceTypes=selected.map((member,index)=>sources.get(member.dataset)?.members[mappings[index].get(name)??'']?.type);
   if(!mappings.some(mapping=>mapping.has(name)))continue;
   const nameWithoutOption=typeName.replace(/^Option\((.+)\)$/,'$1');
   const declared=nameWithoutOption?(targetModel.types?.[nameWithoutOption]??Object.values(targetModel.types??{}).find(t=>
    t.modelLogical==='types/'+encodeURIComponent(nameWithoutOption))):undefined;
   const observed=sourceTypes.find((type):type is Type=>!!type);
   const base=declared??(observed?.kind==='option'?observed.inner:observed)??{kind:'scalar',name:nameWithoutOption||'String'};
   const nullable=mappings.some(mapping=>!mapping.has(name))||sourceTypes.some(type=>type?.kind==='option')||
    (!observed&&typeName.startsWith('Option('));
   members[name]={kind:'dimension',id:name,symbol:name,owner:union.id,type:nullable?{kind:'option',inner:base}:base,capabilities:allCaps};
  }
  const keys=datasetKeys(union);
  return {kind:'dataset',id:union.id,symbol:union.id,rowType:union.rowType,identityKeys:keys,grainKeys:keys,members};
 }
 function modelQuery(n:Node,parameters:Node[],allowMultiPathConnect=false):IntentType {
  if(!model)err(n,'Remote query proof requires a model integration',{code:'model-unavailable',reason:'当前只完成本地检查，远端结果类型尚未由模型证明',suggestion:'配置实现 ModelCheckPort 的集成模块，再进行完整检查'});
  // A domain completion acts on the grouped result. Keep the grouping and
  // projection adjacent through identity expansion and branch alignment.
  const stepsInOrder:Node[]=[];
  for(const step of n.steps){
   if(step.name==='project'&&stepsInOrder.at(-1)?.name==='include_empty'&&stepsInOrder.at(-2)?.name==='group_by'){
    const completion=stepsInOrder.pop()!;
    stepsInOrder.push(step,completion);
   }else stepsInOrder.push(step);
  }
  n=resolvePublicEndpoints({...n,steps:stepsInOrder},model!);
  n=lowerNodeRanking(n,model!,warn);
  n=expandIdentityGroups(n);
  if(n.start.name==='union_all!'&&n.input?.kind==='union_all'&&n.steps[0]?.name==='project'){
   const [project,...steps]=n.steps;
   if(project.args.length!==1||project.args[0].k!=='object')
    err(project,'After union_all!, project requires a named record of common fields');
   // Nullability depends on the selected members. Apply policies on the aligned row.
   const target=n.start.args[0];
   const members=[...model!.abstractDatasetUnions?.values()??[]].filter(u=>u.rowType===target.path[0]).flatMap(u=>u.members??[]);
   const record=project.args[0];
   const policies=record.fields.some((field:Node)=>nullPolicy(field.value));
   const aligned={...project,args:[{...record,fields:record.fields.map((field:Node)=>{
    const value=nullPolicy(field.value)??field.value;
    return {...field,value:collectionCount(value,'out',target.traits??[],members)??value};
   })}]};
   if(policies)steps.unshift({...project,args:[{...record,fields:record.fields.map((field:Node)=>{
    const ref={k:'ref',path:['out',field.name],at:field.value.at,end:field.value.end};
    return {...field,value:nullPolicy(field.value)?{...field.value,args:[ref]}:ref};
   })}]});
   const inputs=n.input.inputs.map((branch:Node)=>{
    const selection=branch.alignedSelection;
    if(!selection)return {...branch,steps:[...branch.steps,aligned]};
    const fields=aligned.args[0].fields.map((field:Node)=>{
     const ref=field.value;
     if(ref.k!=='ref'||ref.path.length!==2)err(ref,'Expected a common member of '+target.path[0]);
     return {...field,value:{...ref,path:['out',selectMember(selection,ref)]}};
    });
    const projection={...aligned,args:[{...record,fields}]};
    return {...branch,bindings:[],input:{kind:'regroup',inputs:[branch]},steps:[projection]};
   });
   n={...n,input:{kind:'union_all',inputs},steps};
  }
  const isBucket=(v:Node)=>v.k==='call'&&['time_bucket','utc_bucket','calendar_bucket','fixed_bucket'].includes(v.name);
  if(!n.input){
   const index=n.steps.findIndex((step:Node)=>step.name==='project');
   const project:Node|undefined=n.steps[index];
   const record=project?.args?.[0];
   const sourceMember=(v:Node)=>v.k==='ref'&&v.path.length===2&&n.bindings.some((b:Node)=>b.name===v.path[0]);
   const referencesRow=(v:Node):boolean=>sourceMember(v)||v.k==='call'&&v.args.some(referencesRow)||
    v.k==='binary'&&(referencesRow(v.left)||referencesRow(v.right))||v.k==='unary'&&referencesRow(v.value);
   const scalarRow=(v:Node):boolean=>isBucket(v)||v.k==='binary'||v.k==='unary'||v.k==='call'&&
    ['or','unwrap_or','case_when','is_some','is_none','in_range','ratio','difference','growth_rate','convert!'].includes(v.name);
   const needsProjection=(v:Node)=>scalarRow(nullPolicy(v)??v)&&referencesRow(v);
   if(record?.k==='object'&&!n.steps.slice(0,index).some((s:Node)=>['group_by','cast_as'].includes(s.name))&&
      n.start.name!=='pair'&&record.fields.some((f:Node)=>needsProjection(f.value))){
    const sourceFields:Node[]=[];
    const names=new Set<string>();
    for(const field of record.fields){
     if(names.has(field.name))err(field,'Duplicate field '+field.name);
     names.add(field.name);
    }
    let next=0;
    const column=(value:Node,name:string):Node=>({...value,k:'ref',path:['out',name]});
    const lowerOperand=(value:Node):Node=>{
     if(!referencesRow(value))return value;
     if(value.k==='call'&&(scalarRow(value)||nullPolicy(value)))return {...value,args:value.args.map(lowerOperand)};
     if(value.k==='binary')return {...value,left:lowerOperand(value.left),right:lowerOperand(value.right)};
     if(value.k==='unary')return {...value,value:lowerOperand(value.value)};
     let name:string;
     do{name='scalar_source_'+next++;}while(names.has(name));
     sourceFields.push({k:'field',name,value,at:value.at});
     return column(value,name);
    };
    const resultFields=record.fields.map((field:Node)=>{
     if(needsProjection(field.value))return {...field,value:lowerOperand(field.value)};
     sourceFields.push(field);
     return {...field,value:column(field.value,field.name)};
    });
    const sourceProject={...project,args:[{...record,fields:sourceFields}]};
    const steps=n.steps.slice(index+1).map((step:Node)=>{
     if(step.name!=='order_by')return step;
     const args=step.args.map((term:Node)=>{
      const value=term.args?.[0];
      if(value?.k!=='ref'||value.path[0]==='out')return term;
      const field=record.fields.find((candidate:Node)=>candidate.value.k==='ref'&&
       candidate.value.path.join('.')===value.path.join('.'));
      if(!field)err(value,'Project the sort column before ordering computed rows');
      return {...term,args:[column(value,field.name)]};
     });
     return {...step,args};
    });
    const leaf={...n,steps:[...n.steps.slice(0,index),sourceProject]};
    n={...n,bindings:[],input:{kind:'regroup',inputs:[leaf]},steps:[{...project,args:[{...record,fields:resultFields}]},...steps]};
   }
  }
  const groupIndex: number=n.input?-1:n.steps.findIndex((step:Node)=>step.name==='group_by');
  const sharedInputReferences=new Map<number,Set<number>>();
  if(groupIndex>=0){
   const group:Node=n.steps[groupIndex],project:Node|undefined=n.steps[groupIndex+1];
   if(group.args.length!==1||group.args[0].k!=='object')err(group,'group_by requires one key record');
   if(project?.name!=='project'||project.args.length!==1||project.args[0].k!=='object')err(group,'Remote group_by requires a following project with named columns');
   const keys=dimensionGroupKeys(n,group.args[0].fields,project!);
   const resultFields:Node[]=project!.args[0].fields;
   const inputFields:Node[]=[];
   const output=(name:string,at:number):Node=>({k:'ref',path:['out',name],at});
   const inputCache=new Map<string,{name:string;value:Node}>();
   const inputKey=(value:Node):string=>JSON.stringify(value,(key,val)=>key==='at'||key==='end'||key==='sourceStart'?undefined:val);
   const input=(value:Node):Node=>{
    const key=inputKey(value);
    const cached=inputCache.get(key);
    if(cached!==undefined){
     const originals:Node[]=[];
     visitEditorRefs([cached.value],ref=>originals.push(ref));
     let index=0;
     visitEditorRefs([value],ref=>{
      const original=originals[index++];
      if(original.at===ref.at)return;
      const locations=sharedInputReferences.get(original.at)??new Set<number>();
      locations.add(ref.at);
      sharedInputReferences.set(original.at,locations);
     });
     return {...output(cached.name,value.at),end:value.end};
    }
    const name='group_input_'+inputFields.length;
    inputCache.set(key,{name,value});
    inputFields.push({k:'field',name,value,at:value.at,end:value.end});
    return {...output(name,value.at),end:value.end};
   };
   const groupedKeys=keys.map(field=>{
    const value=field.value;
    const key=nullPolicy(value)??value;
    if(isBucket(key)&&key.args.length){
     const bucket={...key,args:[input(key.args[0]),...key.args.slice(1)]};
     return {...field,value:key===value?bucket:{...value,args:[bucket]}};
    }
    if(value.name==='allow_none'&&nullPolicy(value))return {...field,value:input(value.args[0])};
    return {...field,value:value.dimensionNullKey
     ?{...value,args:value.args.map(input)}:input(value)};
   });
   // Check source paths before regroup clears their node aliases, including invalid nested paths.
   // The model proves dependency on the group keys for non-aggregate reads.
   const lowerAggregate=(value:Node):Node=>{
    if(value.k==='ref'&&value.path.length>1&&n.bindings.some((binding:Node)=>binding.name===value.path[0]))
     return input(value);
    if(value.k==='projection'&&value.path.length===1)return output(value.path[0],value.at);
    if(value.k==='call'){
     const bind=['count','count_distinct','sum','avg','max','min'].includes(value.name)?input:lowerAggregate;
     return {...value,args:value.args.map(bind)};
    }
    if(value.k==='binary')return {...value,left:lowerAggregate(value.left),right:lowerAggregate(value.right)};
    if(value.k==='unary')return {...value,value:lowerAggregate(value.value)};
    if(value.k==='array')return {...value,items:value.items.map(lowerAggregate)};
    return value;
   };
   const fields=resultFields.map(field=>({...field,value:lowerAggregate(field.value)}));
   if(!inputFields.length&&fields.some(field=>hasAggregate(field.value))){
    const unionBinding=n.start.k==='ref'&&n.start.path.length===1?n.bindings.find((b:Node)=>b.name===n.start.path[0]&&b.value.unionSource):undefined;
    const unionDef=unionBinding&&model!.abstractDatasetUnions?.get(unionBinding.value.args?.[0]?.path?.[0]);
    const firstKey=unionDef?datasetKeys(unionDef)?.[0]??unionDef.members?.[0]?.fields?.[0]?.[0]:undefined;
    if(unionBinding&&firstKey)input({k:'ref',path:[unionBinding.name,firstKey],at:group.at,end:group.end});
    else input({k:'literal',literal:'Int',value:1,at:group.at,end:group.end});
   }
   const projectInput={...project!,args:[{...project!.args[0],fields:inputFields}]};
   const branch={...n,steps:[...n.steps.slice(0,groupIndex),projectInput]};
   n={...n,bindings:[],input:{kind:'regroup',inputs:[branch]},steps:[
    {...group,args:[{...group.args[0],fields:groupedKeys}]},
    {...project!,args:[{...project!.args[0],fields}]},
    ...n.steps.slice(groupIndex+2)
   ]};
  }
  const branchAllowsMultiPath=n.input?.kind==='regroup'&&n.steps[0]?.name==='group_by';
  const firstBranchReference=p.references.length;
  const branches:IntentType[]|undefined=n.input?settle(n.input.inputs,(branch:Node)=>modelQuery(branch,parameters,branchAllowsMultiPath)):undefined;
  let currentOutputNulls=new Map<string,boolean>();
  let preGroupOutputNulls=new Map<string,boolean>();
  let currentOutputTypes=new Map<string,Type>();
  let lastGroupKeyExprs=new Map<string,string>();
  const exprAstKey=(value:Node):string=>
   JSON.stringify(value,(key,val)=>key==='at'||key==='end'||key==='sourceStart'?undefined:val);
  if(branches){
   if(n.input.kind==='regroup'||n.input.kind==='lookup_identity'){
    currentOutputNulls=new Map(intentNullability.get(branches[0]));
    currentOutputTypes=new Map(intentColumnTypes.get(branches[0]));
   }else if(n.input.kind==='union_all'){
    const keys=new Set(branches.flatMap(branch=>[...(intentNullability.get(branch)?.keys()??[])]));
    for(const key of keys){
     currentOutputNulls.set(key,branches.some(branch=>intentNullability.get(branch)?.get(key)??true));
    }
    for(const [k,t] of intentColumnTypes.get(branches[0])??[])currentOutputTypes.set(k,t);
   }
  }
  // The branch checks a shared input once. Keep editor metadata for every use.
  if(sharedInputReferences.size){
   for(const reference of p.references.slice(firstBranchReference)){
    for(const at of sharedInputReferences.get(reference.at)??[]){
     p.references.push({...reference,at});
    }
   }
  }
  const nodes:ScanSource['nodes']=[];
  const aliases=new Map<string,number>();
  const unionMeta=new Map<number,{union:UnionSet;traits:Node[];branchSelections:Node[]}>();
  for(const binding of n.bindings){
   if(binding.name==='out'||aliases.has(binding.name))err(binding,'Duplicate or reserved node alias '+binding.name);
   const call=binding.value;
   const firstArg=call.args?.[0];
   const maybeUnion=firstArg?.k==='ref'&&firstArg.path.length===1?model!.abstractDatasetUnions?.get(firstArg.path[0]):undefined;
   if(call.k==='call'&&call.name==='from'&&(call.unionSource||maybeUnion?.members)){
    const [source,...selection]=call.args as Node[];
    const union=model!.abstractDatasetUnions!.get(source.path[0]);
    if(!union?.members)return err(source,'Unknown abstract union symbol '+source.path[0]);
    const traits:Node[]=source.traits??[];
    const members=union.members;
    const requested=selection.length?selection.map(node=>{
     const ds=node.k==='ref'&&node.path.length===1?findDataset(model!,node.path[0]):undefined;
     return members.find(m=>m.dataset===ds?.id)??err(node,'Select a concrete member of '+union.id,{code:'abstract-union'});
    }):members.filter(m=>union.datasets.includes(m.dataset));
    if(new Set(requested).size!==requested.length)err(source,'Select each member of '+union.id+' at most once',{code:'abstract-union'});
    const selected=selectMembers(requested,traits,source.scope??source);
    const dataset=synthesizeUnionDataset(union,selected,model!);
    const rootType:Type={kind:'schema',fields:Object.fromEntries(Object.entries(dataset.members).map(([key,m])=>[key,m.type]))};
    for(const eb of n.editorBindings??[]){
     if(eb.path[0]===binding.name)p.references.push({at:eb.at,path:eb.displayPath,type:rootType,rootType});
    }
    visitEditorRefs(n.steps,ref=>{
     if(ref.path[0]!==binding.name)return;
     const type=ref.path.length===1?rootType:rootType.fields?.[ref.path[1]];
     if(type)p.references.push({at:ref.at,path:ref.displayPath??ref.path,type,rootType});
    });
    const reqTraits=traits.filter(t=>!t.optional).map(t=>t.path[0]);
    const optTraits=traits.filter(t=>t.optional).map(t=>t.path[0]);
    const dsSymbols=selection.length?selection.map(node=>findDataset(model!,node.path[0])?.symbol??node.path[0]):undefined;
    const unionSpec:UnionNodeSpec={
     id:union.id,
     ...(dsSymbols?.length?{datasets:dsSymbols}:{}),
     ...(reqTraits.length?{traits:reqTraits}:{}),
     ...(optTraits.length?{optionalTraits:optTraits}:{}),
    };
    const index=nodes.length;aliases.set(binding.name,index);
    const node:ScanSource['nodes'][number]={kind:'node',index,id:'node_'+index,dataset,union:unionSpec};
    nodes.push(node);modelLocations.set(node,source);
    unionMeta.set(index,{union,traits,branchSelections:selection});
    continue;
   }
   if(call.k!=='call'||call.name!=='from'||call.args.length!==1||call.args[0].k!=='ref'||call.args[0].path.length!==1)err(binding,'from requires an exported static Dataset symbol in query!');
   const symbol=call.args[0].path[0],dataset=findDataset(model!,symbol);
   if(!dataset)return err(call.args[0],'Unknown model Dataset symbol '+symbol);
   const index=nodes.length;aliases.set(binding.name,index);const node={kind:'node' as const,index,id:'node_'+index,dataset};nodes.push(node);modelLocations.set(node,call.args[0]);
  }
  let pair:ScanSource['pair'];
  if(!branches&&n.start.k==='call'&&n.start.name==='pair'){
   if(n.start.args.length!==2||n.start.args.some((a:Node)=>a.k!=='ref'||a.path.length!==1||!aliases.has(a.path[0])))err(n.start,'pair requires two bound model nodes');
   pair={left:aliases.get(n.start.args[0].path[0])!,right:aliases.get(n.start.args[1].path[0])!};
   if(pair.left===pair.right)err(n.start,'pair requires two independent model populations');
  }else if(!branches&&(n.start.k!=='ref'||n.start.path.length!==1||!aliases.has(n.start.path[0])))err(n.start,'Model plan requires a bound model node or a lowered pair input');
  function predicatePolicy(value:Node):Node{
   const predicate=nullPolicy(value);
   if(predicate)return {...value,name:'unwrap_or',args:[predicatePolicy(predicate),
    {k:'literal',literal:'Bool',value:value.name==='allow_none',at:value.at,end:value.end}]};
   if(value.k==='binary'&&['&&','||'].includes(value.op))
    return {...value,left:predicatePolicy(value.left),right:predicatePolicy(value.right)};
   if(value.k==='unary'&&value.op==='!')return {...value,value:predicatePolicy(value.value)};
   return value;
  }
  function isExprNullable(expr:QueryExprType,presence:Map<number,boolean>,outputNulls:Map<string,boolean>):boolean{
   switch(expr.kind){
    case 'literal':return expr.value===null;
    case 'parameter':return expr.type.kind==='option';
    case 'member':case 'mapped_comparison':case 'utc_bucket':case 'calendar_bucket':case 'to_datetime_utc':
     return expr.member.type.kind==='option'||!!presence.get(expr.node);
    case 'subnet':case 'cast_null':case 'fixed_bucket':return true;
    case 'exists_ref':case 'collection_count':return false;
    case 'output':return outputNulls.get(expr.name)??false;
    case 'convert':case 'projected_bucket':case 'unary':return isExprNullable(expr.value,presence,outputNulls);
    case 'binary':return isExprNullable(expr.left,presence,outputNulls)||isExprNullable(expr.right,presence,outputNulls);
    case 'call':{
     if(['is_some','is_none','count','count_if','count_distinct','unwrap_or','deny_none','allow_none'].includes(expr.name))return false;
     if(['sum','avg','min','max','ratio','growth_rate','or'].includes(expr.name))return true;
     if(expr.name==='case_when')return expr.args.length>=3&&(isExprNullable(expr.args[1],presence,outputNulls)||isExprNullable(expr.args[2],presence,outputNulls));
     return expr.args.some(arg=>isExprNullable(arg,presence,outputNulls));
    }
    default:return false;
   }
  }
  function warnNullableNegation(expr:QueryExprType,presence:Map<number,boolean>,outputNulls:Map<string,boolean>,fallbackAt:number){
   if(expr.kind==='call'&&['unwrap_or','deny_none','allow_none'].includes(expr.name))return;
   if(expr.kind==='binary'&&['&&','||'].includes(expr.op)){
    warnNullableNegation(expr.left,presence,outputNulls,fallbackAt);
    warnNullableNegation(expr.right,presence,outputNulls,fallbackAt);
    return;
   }
   const negated=expr.kind==='binary'&&expr.op==='!='||
    expr.kind==='mapped_comparison'&&expr.op==='Ne'||
    expr.kind==='unary'&&expr.op==='!'||
    expr.kind==='subnet'&&expr.negate||
    expr.kind==='call'&&['not_contains','not_starts_with','not_ends_with'].includes(expr.name);
   if(negated&&isExprNullable(expr,presence,outputNulls)){
    const node=modelLocations.get(expr);
    const at=node?.sourceStart??node?.at??fallbackAt;
    const end=node?.end;
    const exprText=end!==undefined?source.slice(at,end):node?expressionHint(node):'condition';
    warn({
     at,end,code:'nullable-negation-predicate',expression:exprText,
     message:'Negated nullable predicate defaults to excluding unknown (None) rows',
     reason:'可空否定条件 '+exprText+' 可能返回 None，默认按不包含未知（deny_none）处理',
     suggestion:'若确认排除未知值请用 deny_none('+exprText+') 显式声明；若应包含未知值请改用 allow_none('+exprText+')'
    });
   }
  }
  function exprOutputType(expr:QueryExprType):Type|undefined{
   switch(expr.kind){
    case 'member':return expr.member.type;
    case 'output':return currentOutputTypes.get(expr.name);
    case 'literal':case 'parameter':return expr.type;
    case 'unary':return exprOutputType(expr.value);
    case 'utc_bucket':case 'calendar_bucket':case 'projected_bucket':
     return isCalendarPart(expr.unit)?scalar('Int'):{...sharedTypes.Instant,wireStorage:'DateTimeUtc',codec:instantWireCodec('DateTimeUtc')};
    case 'fixed_bucket':
     return optional({...sharedTypes.Instant,wireStorage:'DateTimeUtc',codec:instantWireCodec('DateTimeUtc')});
    case 'call':
     if(['deny_none','allow_none','unwrap_or','or'].includes(expr.name))return exprOutputType(expr.args[0]);
     if(expr.name==='case_when')return exprOutputType(expr.args[1]);
     return undefined;
    default:return undefined;
   }
  }
  function isPredicateExpression(expr:QueryExprType):boolean {
   if(expr.kind==='binary')return ['==','!=','<','>','<=','>=','&&','||'].includes(expr.op);
   if(expr.kind==='unary')return expr.op==='!';
   if(expr.kind==='call'){
    if(expr.name==='or'||expr.name==='unwrap_or')return expr.args.length===2&&isPredicateExpression(expr.args[0]);
    return ['contains','not_contains','starts_with','ends_with','contains_exact','starts_with_exact','ends_with_exact','is_some','is_none'].includes(expr.name);
   }
   return ['mapped_comparison','subnet','exists_ref'].includes(expr.kind);
  }
  function warnPredicateFallback(value:Node,expr:QueryExprType){
   if(expr.kind!=='call'||expr.name!=='or'||expr.args.length!==2||!expr.args.every(isPredicateExpression))return;
   warn({at:value.sourceStart??value.at,end:value.end,expression:expressionHint(value),code:'predicate-fallback',stage:'model',
    message:'or selects the first non-null predicate result, including False',
    suggestion:'如果任一条件成立即可匹配，请用 || 连接两个条件；如果仅在左侧为空时取右侧，请保留 or。'});
  }
  function expression(value:Node,allowNotNone=false):QueryExprType {
   const result=expressionValue(value,allowNotNone);
   modelLocations.set(result,value);
   warnPredicateFallback(value,result);
   return result;
  }
  function expressionValue(value:Node,allowNotNone=false):QueryExprType {
   if(value.k==='nav')return err(value,'Relation navigation ->'+value.role+' cannot be used as a scalar value',{code:'nav-in-expression',end:value.end,suggestion:'关系导航 ->'+value.role+' 只能写在 connect(...) 或 filter(exists(...)) 中。'});
   if(value.k==='call'&&value.name==='convert!'){
    const target=conversionTarget(value);
    return {kind:'convert',value:expression(value.args[0]),target:target.modelLogical??target.name!};
   }
   if(value.k==='projection'&&branches&&value.path.length===1&&!value.path[0].endsWith('?'))return {kind:'output',name:value.path[0]};
   if(value.k==='collection_count')return {kind:'collection_count',member:value.member};
   if(value.k==='cast_null')return {kind:'cast_null',dataset:value.dataset,member:value.member};
   if(value.k==='call'&&value.name==='count'&&value.args.length===1&&value.args[0].k==='ref'&&value.args[0].path.length===2){
    const idx=aliases.get(value.args[0].path[0]);
    const meta=idx===undefined?undefined:unionMeta.get(idx);
    if(meta){
     const cc=collectionCount(value,value.args[0].path[0],meta.traits,meta.union.members??[]);
     if(cc)return {kind:'collection_count',member:cc.member};
    }
   }
   if(value.k==='call'&&['count','count_if','count_distinct','sum','avg','min','max'].includes(value.name)){
    if(pair&&allowNotNone&&['sum','avg','min','max'].includes(value.name)){
     if(value.args.length!==1)err(value,'Pair aggregation requires one source column');
     const input=expression(value.args[0]);
     if(input.kind!=='member'||input.member.kind!=='dimension')err(value,'Pair aggregation requires a row-level model member');
     return {kind:'call',name:value.name,args:[input]};
    }
    err(value,'Remote aggregate '+value.name+' requires an explicit group_by before project',{
     code:'remote-aggregate-group-by',end:value.end,
     suggestion:'按题目口径用 group_by({键: 来源.字段}) 声明分组键，随后在 project 中计算。若需汇总全部匹配行，使用 group_by({})。参见 ops::group_by'
    });
   }
   // Pure scalar computations can be evaluated before the remote query.
   if((value.k==='binary'&&['+','-','*','/','%'].includes(value.op)||
       value.k==='unary'&&value.op==='-'||
       value.k==='call'&&['time_bucket','instant_from_epoch_millis','Instant','at_time','rolling_range','day_range','time_window','time_windows','date_of','shift_date'].includes(value.name))&&!usesNode(value)){
    return scalarParameter(value);
   }
   if(value.k==='exists_ref'){
    const index=existenceSlots.get(value.slot);
    if(index===undefined)return err(value,'Existence predicate is outside its source scope');
    return {kind:'exists_ref',index};
   }
   if(value.k==='literal')return {kind:'literal',value:value.value,type:scalar(value.literal)};
   if(value.k==='object'){
    const fields:Record<string,QueryExprType>=Object.create(null);
    settle(value.fields,(field:Node)=>{if(Object.hasOwn(fields,field.name))err(field,'Duplicate projection '+field.name);fields[field.name]=expression(field.value,true);});
    return {kind:'record',fields};
   }
   if(value.k==='ref'){
    const [alias,...path]=value.path;
    if(alias==='out'){
     if(path.length!==1)err(value,'Projected column is not a model node: '+expressionHint(value),{
      code:'projected-column-path',end:value.end,
      reason:!path.length?'这里需要具名结果列。':'投影结果只保留具名列，不能通过列 '+path[0]+' 继续访问模型成员。',
      suggestion:'需要的属性应在模型节点仍可见时分别投影。再次分组时，非聚合列须由分组键确定。'
     });
     return {kind:'output',name:path[0]};
    }
    const index=aliases.get(alias);
    if(index!==undefined){
     const dataset=nodes[index].dataset,rootType:Type={kind:'schema',fields:Object.fromEntries(Object.entries(dataset.members).map(([key,m])=>[key,m.type]))};
     if(path.length!==1)p.references.push({at:value.at,path:value.displayPath??value.path,type:rootType,rootType});
     const [memberName]=path;
     const member=memberName!==undefined&&Object.hasOwn(dataset.members,memberName)?dataset.members[memberName]:undefined;
     const aliasDisplay=(value.displayPath??value.path)[0];
     if(!member&&memberName!==undefined&&model&&datasetNavRoles(model,dataset.id).includes(memberName)){
      return err(value,'Unknown model member '+expressionHint(value)+'; ->'+memberName+' is a relation navigation',{
       code:'member-is-nav-role',end:value.end,
       reason:dataset.symbol+' 没有字段 '+memberName+'；->'+memberName+' 是关系导航。',
       suggestion:'请用 connect(deny_none('+aliasDisplay+'->'+memberName+') as peer) 引入对端节点，或用 filter(exists('+aliasDisplay+'->'+memberName+' as peer, ...))。'
      });
     }
     if(path.length!==1)err(value,'Use node.member for model dimensions and measures');
     if(!member){
      const members=Object.keys(dataset.members).sort();
      const memberSummary=members.length<=12
       ? members.join('、')
       : members.slice(0,10).join('、')+' 等共 '+members.length+' 个成员';
      if(nodes.length<=1){
       return err(value,'Unknown model member '+expressionHint(value),{
        code:'unknown-model-member',end:value.end,
        reason:dataset.symbol+' 不存在成员 '+path[0]+'。可用成员：'+memberSummary,
        suggestion:members.length<=12
         ? '请改用 '+dataset.symbol+' 的已有成员（'+memberSummary+'），或确认需求维度是否存在于当前模型。project 后使用 $.列名引用新列'
         : '请改用 '+dataset.symbol+' 的已有成员（如 '+members.slice(0,10).join('、')+'），完整成员用 dari_kg_info(["'+dataset.symbol+'"]) 查看。project 后使用 $.列名引用新列'
       });
      }
      return err(value,'Unknown model member '+expressionHint(value),{
       code:'unknown-model-member',end:value.end,
       reason:dataset.symbol+' 不存在成员 '+path[0]+'（绑定 '+aliasDisplay+' 仅指向该节点，关系计划不会合并所有已连接节点的成员）。可用成员：'+memberSummary,
       suggestion:'若 '+path[0]+' 属于其他已连接节点，请通过对应节点别名引用；否则改用 '+dataset.symbol+' 的已有成员（'+memberSummary+'），或用 dari_kg_info(["'+dataset.symbol+'"]) 查看。project 后使用 $.列名引用新列'
      });
     }
     if(member.owner!==dataset.id)err(value,'Model member does not belong to its Dataset');
     p.references.push({at:value.at,path:value.displayPath??value.path,type:member.type,rootType,symbol:dataset.symbol+'.'+member.symbol});
     return {kind:'member',node:index,member};
    }
   }
   if(value.k==='call'&&['in_subnet','not_in_subnet'].includes(value.name)){
    const [address,subnet]=value.args;
    if(value.args.length!==2||subnet.k!=='literal'||typeof subnet.value!=='string')
     return err(value,'Remote subnet filters require an IPv4 dimension and a canonical CIDR string literal');
    const input=expression(address);
    if(input.kind!=='member'||input.member.kind!=='dimension')
     return err(address,'Remote subnet filters require a direct IPv4 dimension');
    return {kind:'subnet',value:input,cidr:subnet.value,negate:value.name==='not_in_subnet'};
   }
   if(value.k==='call'&&value.name==='in_range'){
    if(value.args.length!==2)err(value,'in_range requires a column expression and a TimeRange or DateRange');
    const [lhsNode,rhsNode]=value.args;
    if(usesNode(rhsNode))err(rhsNode,'in_range range must be independent of remote query rows');
    const rhsType=infer(rhsNode);
    if(rhsType.kind!=='range'||!['TimeRange','DateRange'].includes(rhsType.name!))
     err(rhsNode,'in_range second argument requires TimeRange or DateRange; got '+show(rhsType));
    const left=expression(lhsNode);
    const lhsType=exprOutputType(left);
    if(lhsType){
     const expected=rhsType.name==='DateRange'?'LocalDate':'Instant';
     const actual=semantic(present(lhsType))??present(lhsType).name;
     if(actual!==expected)err(lhsNode,'in_range requires '+expected+' for '+rhsType.name+'; got '+show(lhsType));
    }
    const targetStorage=lhsType&&timeType(lhsType)?storage(lhsType).type:undefined;
    const startNode:Node={k:'field',base:rhsNode,field:'start',at:rhsNode.at,end:rhsNode.end};
    const endNode:Node={k:'field',base:rhsNode,field:'end',at:rhsNode.at,end:rhsNode.end};
    const ge:QueryExprType={kind:'binary',op:'>=',left,right:scalarParameter(startNode,targetStorage)};
    const lt:QueryExprType={kind:'binary',op:'<',left,right:scalarParameter(endNode,targetStorage)};
    modelLocations.set(ge,value);
    modelLocations.set(lt,value);
    return {kind:'binary',op:'&&',left:ge,right:lt};
   }
   if(value.k==='call'&&['to_datetime_utc','to_epoch_millis','to_datetime_tz'].includes(value.name)){
    err(value,value.name+' has been removed; Instant unifies time encodings automatically',{code:'time-semantics'});
   }
   if(value.k==='call'&&['utc_bucket','calendar_bucket'].includes(value.name)){
    err(value,value.name+' has been removed; use time_bucket(ts, unit) for UTC or time_bucket(ts, unit, zone) for a calendar timezone',{code:'time-semantics'});
   }
   if(value.k==='call'&&value.name==='fixed_bucket'){
    if(value.args.length!==4)err(value,'fixed_bucket requires an Instant, origin, width Duration and bucket count');
    const [timestamp,start,widthNode,count]=value.args;
    if(usesNode(widthNode))err(widthNode,'fixed_bucket width must be a constant Duration');
    const widthType=infer(widthNode);
    let widthMs:number;
    if(semantic(widthType)==='Duration'&&widthType.kind!=='option'){
     const evaluated=constant(widthNode);
     if(typeof evaluated!=='number'||!Number.isSafeInteger(evaluated)||evaluated<=0)err(widthNode,'fixed_bucket requires a positive constant Duration');
     widthMs=evaluated;
    }else if(widthNode.k==='literal'&&widthNode.literal==='Int'&&Number.isSafeInteger(widthNode.value)&&widthNode.value>0){
     widthMs=widthNode.value;
    }else{
     return err(widthNode,'fixed_bucket width requires a positive constant Duration (e.g. hours(1), minutes(5))');
    }
    if(count.k!=='literal'||count.literal!=='Int'||!Number.isSafeInteger(count.value)||count.value<=0)
     err(count,'fixed_bucket requires a positive integer literal bucket count');
    if(!Number.isSafeInteger(widthMs*count.value))err(count,'fixed_bucket window exceeds the exact millisecond range');
    const origin=scalarParameter(start,'DateTimeUtc');
    if(origin.kind!=='parameter'||origin.type.kind==='option'||!timeType(origin.type))
     err(start,'fixed_bucket requires a nonnullable Instant origin');
    const input=expression(timestamp),tsType=exprOutputType(input);
    if(tsType&&!timeType(tsType))err(timestamp,'fixed_bucket requires an Instant column');
    const bucket:QueryExprType={kind:'fixed_bucket',value:input,origin,width:widthMs,count:count.value};
    modelLocations.set(bucket,value);
    return bucket;
   }
   if(value.k==='call'&&value.name==='time_bucket'){
    const zoned=value.args.length===3;
    if(value.args.length<2||value.args.length>3)err(value,'time_bucket requires an Instant, a static BucketUnit'+(zoned?' and a TimeZone parameter':''));
    const input=expression(value.args[0]),unit=bucketUnit(value.args[1]);
    const zoneExpression=zoned?value.args[2]:undefined;
    const literalUtc=zoned&&(unit==='Hour'||unit==='Day')&&
     zoneExpression?.k==='call'&&zoneExpression.name==='TimeZone'&&zoneExpression.args.length===1&&
     zoneExpression.args[0].k==='literal'&&zoneExpression.args[0].literal==='String'&&
     (zoneExpression.args[0].value==='UTC'||zoneExpression.args[0].value==='Etc/UTC');
    let timeZone:QueryExprType|undefined;
    if(literalUtc){
     const zoneType=infer(zoneExpression!);
     if(zoneType.kind==='option'||zoneType.name!=='TimeZone')
      return err(zoneExpression!,'time_bucket requires a nonnullable TimeZone parameter');
    }else if(zoned){
     timeZone=expression(zoneExpression!);
     if(timeZone.kind!=='parameter'||timeZone.type.name!=='TimeZone'||timeZone.type.kind==='option')
      return err(zoneExpression!,'time_bucket requires a nonnullable TimeZone parameter');
    }
    if(input.kind==='output'){
     const outType=currentOutputTypes.get(input.name);
     if(outType&&!timeType(outType))return err(value.args[0],'time_bucket requires an Instant column');
     return {kind:'projected_bucket',value:input,unit,timeZone};
    }
    if(input.kind!=='member'||input.member.kind!=='dimension'||!timeType(input.member.type))return err(value.args[0],'time_bucket requires an Instant column');
    const conversion=storage(input.member.type).type==='EpochMillis';
    const base={node:input.node,member:input.member,...(conversion?{conversion:true as const}:{}),unit};
    if(timeZone)return {kind:'calendar_bucket',...base,timeZone};
    return {kind:'utc_bucket',...base};
   }
   if(nullPolicy(value)){
    if(!allowNotNone)err(value,value.name+' must wrap a complete filter predicate, group key or projection field');
    const inner=expression(value.args[0]);
    if(value.name==='allow_none')return inner;
    const presence=modelPresence(pair?.left??aliases.get(n.start.path[0])!,pair,steps,nodes.length);
    if(inner.kind!=='member')return err(value.args[0],'Remote deny_none requires a direct model member',{code:'deny-none-member'});
    if(inner.member.type.kind!=='option'&&!(inner.member.kind==='dimension'&&presence.get(inner.node)))
     err(value.args[0],'deny_none requires Option(T); '+inner.member.symbol+' is already nonnullable ('+show(inner.member.type)+')',{
      code:'deny-none-member',suggestion:'直接投影该成员'
     });
    return {kind:'call',name:'deny_none',args:[inner]};
   }
   if(value.k==='binary'&&['in','not_in'].includes(value.op)){
    if(value.right.k!=='array'||!value.right.items.length)err(value.right,value.op+' requires a nonempty list of values');
    const left=expression(value.left);
    if(left.kind==='member'){
     if(left.member.kind!=='dimension'||left.member.capabilities&&!left.member.capabilities.filters.includes('Eq'))
      return err(value.left,'in requires a dimension supporting Eq');
    }else if(left.kind!=='output')return err(value.left,'in requires a model dimension or projected column');
    const items:Node[]=value.right.items;
    const terms=items.map(item=>{
     if(usesNode(item))err(item,'in list entries must be independent of model rows');
     const actual=infer(item),expected=left.kind==='member'?present(left.member.type):undefined;
     if(expected&&(actual.kind==='option'||(!same(expected,actual)&&!sameQuantityFamily(expected,actual))))err(item,'in expects '+show(expected)+' values; got '+show(actual),{suggestion:comparisonSuggestion(left.kind==='member'?left.member.type:expected,actual)});
     return expression({...value,op:'==',right:item});
    });
    const membership=terms.slice(1).reduce<QueryExprType>((left,right)=>({kind:'binary',op:'||',left,right}),terms[0]);
    return value.op==='not_in'?{kind:'unary',op:'!',value:membership}:membership;
   }
   if(value.k==='binary'){
    if(['==','!='].includes(value.op)){
     const right=variant(value.right),left=variant(value.left),tag=right??left;
     if(tag){
      const column=expression(right?value.left:value.right);
      if(column.kind==='member'&&column.member.kind==='dimension'){
       if(!same(present(column.member.type),tag.type))return err(value,'Semantic equality requires the same business type; got '+show(column.member.type)+' and '+show(tag.type),{code:'type-mismatch',reason:'raw 编码与语义分类不能混用',suggestion:'比较模型发布的语义计算字段与同类型具名成员；原始字段只与原始类型的值比较'});
       return {kind:'mapped_comparison',node:column.node,member:column.member,logical:tag.type.name!,value:tag.name,op:value.op==='=='?'Eq':'Ne'};
      }
     }
    }
    const comparison=['==','!=','<','>','<=','>='].includes(value.op);
    const otherOperand=(node:Node,peer:QueryExprType)=>{
     const peerType=exprOutputType(peer);
     const target=peerType&&timeType(peerType)?storage(peerType).type:undefined;
     if(comparison&&target&&!usesNode(node)&&['DateTimeUtc','EpochMillis'].includes(target)&&!variant(node))
      return scalarParameter(node,target);
     if(comparison&&peerType&&!usesNode(node)&&!variant(node)){
      const peerBase=present(peerType);
      if(peerBase.conversionUnit&&peerBase.name&&builtinTypes[peerBase.name]&&storage(builtinTypes[peerBase.name]).type==='Float'){
       const argType=infer(node);
       const argBase=present(argType);
       if(sameQuantityFamily(argBase,peerBase)&&argBase.name!==peerBase.name){
        const converted:Node={
         k:'call',name:'convert!',at:node.at,end:node.end,
         args:[node,{k:'ref',path:[peerBase.name],at:node.at,end:node.end}],
         conversionFactor:argBase.conversionUnit!.scale/peerBase.conversionUnit!.scale,
         resolvedType:argType.kind==='option'?optional(builtinTypes[peerBase.name]):builtinTypes[peerBase.name],
        };
        return scalarParameter(converted);
       }
      }
     }
     return expression(node);
    };
    const reverse=comparison&&!usesNode(value.left)&&usesNode(value.right);
    const first=expression(reverse?value.right:value.left);
    const left=reverse?otherOperand(value.left,first):first;
    const right=reverse?first:otherOperand(value.right,first);
    const exprType=(e:QueryExprType):Type|undefined=>{const direct=exprOutputType(e);return direct?present(direct):e.kind==='unary'&&e.op==='-'?exprType(e.value):undefined;};
    const a=exprType(left),b=exprType(right);
    if(a&&b&&['==','!=','<','>','<=','>='].includes(value.op)&&!comparableTypes(a,b,value.op,model)){
     err(value,'Cannot compare '+show(a)+' and '+show(b),{
      code:'incompatible-comparison',suggestion:comparisonSuggestion(a,b)
     });
    }
    return {kind:'binary',op:value.op,left,right};
   }
   if(value.k==='unary')return {kind:'unary',op:value.op,value:expression(value.value)};
   if(value.k==='call'&&['difference','ratio','growth_rate','contains','not_contains','starts_with','ends_with','contains_exact','starts_with_exact','ends_with_exact','is_some','is_none','unwrap_or','or'].includes(value.name))return {kind:'call',name:value.name,args:value.args.map(expression)};
   function usesNode(v:Node):boolean{return v.k==='ref'&&(aliases.has(v.path[0])||v.path[0]==='out')||v.k==='call'&&v.args.some(usesNode)||v.k==='binary'&&(usesNode(v.left)||usesNode(v.right))||v.k==='unary'&&usesNode(v.value);}
   if(value.k==='call'&&value.name==='case_when'&&usesNode(value)){
    const cond=expression(predicatePolicy(value.args[0]));
    warnNullableNegation(cond,modelPresence(pair?.left??aliases.get(n.start.path[0])!,pair,steps,nodes.length),currentOutputNulls,value.args[0].at);
    return {kind:'call',name:value.name,args:[cond,...value.args.slice(1).map((arg:Node)=>expression(arg))]};
   }
   if(usesNode(value))err(value,'Computed model expression '+(value.name??value.k)+' cannot be a query parameter; use a published member or a supported remote expression. For display labels, project the source fields and use figure field mappings');
   return scalarParameter(value);
  }
  function scalarParameter(value:Node,target?:string):QueryExprType {
   let inferred=infer(value);
   if(target&&timeType(inferred)&&(target==='EpochMillis'||target==='DateTimeUtc')){
    const baseType=present(inferred);
    const wrapped={...baseType,wireStorage:target,codec:instantWireCodec(target),modelLogical:target};
    inferred=inferred.kind==='option'?optional(wrapped):wrapped;
   }
   const base=present(inferred);
   const published=!timeType(base)&&base.name&&sharedTypes[base.name]&&Object.values(model!.types??{}).find(t=>t.modelLogical&&same(t,base));
   const t=published?(inferred.kind==='option'?optional(published):published):inferred;
   if(!['scalar','nominal'].includes(present(t).kind))err(value,'Query parameters must be logical scalars');
   const literalFalse=value.k==='literal'&&value.value===false;
   const literalTrue=value.k==='literal'&&value.value===true;
   return {kind:'parameter',index:parameters.push(value)-1,type:t,...(literalFalse?{literalFalse:true}:{}),...(literalTrue?{literalTrue:true}:{})};
  }
  const existenceSlots=new Map<string,number>();
  let existenceIndex=0;
  function minimumMatches(value:Node|undefined):number|undefined{
   if(!value)return;
   if(value.k!=='literal'||!Number.isSafeInteger(value.value)||value.value<1)
    err(value,'exists minimum match count requires a positive integer literal');
   return value.value;
  }
  for(const [index,meta] of unionMeta){
   const bfs:NonNullable<UnionNodeSpec['branchFilters']>=[];
   const unionNode=nodes[index];
   const savedDataset=unionNode.dataset;
   for(const sel of meta.branchSelections){
    if(!sel.branchFilters?.length)continue;
    const concrete=sel.k==='ref'&&sel.path.length===1?findDataset(model!,sel.path[0]):undefined;
    if(!concrete)continue;
    const savedAlias=aliases.get(sel.branchAlias);
    aliases.set(sel.branchAlias,index);
    unionNode.dataset=concrete;
    try{
     const predicates=sel.branchFilters.map((bfStep:Node)=>expression(predicatePolicy(bfStep.args[0])));
     bfs.push({dataset:concrete.id,predicates});
    }finally{
     unionNode.dataset=savedDataset;
     if(savedAlias===undefined)aliases.delete(sel.branchAlias);
     else aliases.set(sel.branchAlias,savedAlias);
    }
   }
   if(bfs.length)unionNode.union!.branchFilters=bfs;
  }
  const steps:QueryOperation[]=[];
  const currentPresence=()=>branches?new Map<number,boolean>():modelPresence(pair?.left??aliases.get(n.start.path[0])!,pair,steps,nodes.length);
  let invalidPredicate=false;
  for(const original of n.steps){
   const predicateIndex=original.name==='filter'&&original.args.length===1?0:original.name==='exists'?3:-1;
   const step=predicateIndex<0?original:{...original,args:original.args.map((arg:Node,i:number)=>i===predicateIndex?predicatePolicy(arg):arg)};
   const before=steps.length;
   if(step.name==='include_empty'){
    if(step.args.length)err(step,'include_empty takes no arguments');
    steps.push({kind:'include_empty'});
   }else if(step.name==='identity_join'){
    const edge=step.edge&&model!.relations?.[step.edge.path[0]];
    if(step.edge&&!edge)err(step.edge,'Unknown published Relation symbol '+step.edge.path[0]);
    if(branches?.length===2&&['left_join','expand_optional','inner_join','expand'].includes(step.mode)){
     const leftNulls=intentNullability.get(branches[0])??new Map<string,boolean>();
     const rightNulls=intentNullability.get(branches[1])??new Map<string,boolean>();
     const leftTypes=intentColumnTypes.get(branches[0])??new Map<string,Type>();
     const rightTypes=intentColumnTypes.get(branches[1])??new Map<string,Type>();
     const leftOuter=step.mode==='left_join'||step.mode==='expand_optional';
     const next=new Map<string,boolean>(leftNulls);
     const nextTypes=new Map<string,Type>(leftTypes);
     for(const [col,isNull] of rightNulls){
      if(!leftNulls.has(col))next.set(col,isNull||leftOuter);
     }
     for(const [col,t] of rightTypes){
      if(!nextTypes.has(col))nextTypes.set(col,t);
     }
     currentOutputNulls=next;
     currentOutputTypes=nextTypes;
    }else if(branches?.length){
     currentOutputNulls=new Map(intentNullability.get(branches[0]));
     currentOutputTypes=new Map(intentColumnTypes.get(branches[0]));
    }
    steps.push({kind:'identity_join',minCount:minimumMatches(step.minCount),keys:step.keys,mode:step.mode,marker:step.marker,relation:step.wireSymbol??edge?.wireSymbol??edge?.symbol,...(step.stripPeers?{stripPeers:true}:{})});
   }else if(step.name==='connect'||step.name==='exists'){
    const [argument,from,to,predicate,minCount]=step.args;
    const policy=step.name==='connect'&&argument?.k==='call'&&['allow_none','deny_none'].includes(argument.name)?argument:undefined;
    if(policy&&policy.args.length!==1)err(policy,'Relation policy requires one published Relation');
    const relation=policy?policy.args[0]:argument;
    if(step.args.length!==(step.name==='exists'?(minCount?5:4):3)||relation.k!=='ref'||relation.path.length!==1||from.k!=='ref'||from.path.length!==1||to.k!=='ref'||to.path.length!==1)err(step,step.name+' requires a published Relation symbol and two bound nodes'+(step.name==='exists'?' followed by a peer predicate':''));
    const a=aliases.get(from.path[0]),b=aliases.get(to.path[0]);
    const declaredConcrete=model!.relations?.[relation.path[0]];
    const unionCandidates=[a,b].flatMap(idx=>{
     const meta=idx===undefined?undefined:unionMeta.get(idx);
     return meta?(meta.union.relations??[]).filter(edge=>edge.symbol===relation.path[0]).map(edge=>({edge,meta,unionIdx:idx!})):[];
    });
    const unionHit=declaredConcrete?undefined:unionCandidates[0];
    const declared:RelationSymbol|undefined=declaredConcrete??(unionHit?{
     kind:'relation',id:unionHit.edge.symbol,symbol:unionHit.edge.symbol,
     from:nodes[unionHit.unionIdx].dataset.id,to:unionHit.edge.peer,
     fromCardinality:(unionHit.edge.cardinality?.from??'Many0') as RelationSymbol['fromCardinality'],
     toCardinality:(unionHit.edge.cardinality?.to??'Many0') as RelationSymbol['toCardinality'],
     fromRole:unionHit.edge.fromRole,toRole:unionHit.edge.toRole,
    }:undefined);
    if(!declared)err(relation,'Unknown published Relation symbol '+relation.path[0]);
    const isMultiPathConnect=!!declared?.paths&&step.name==='connect';
    if(isMultiPathConnect){
     if(!allowMultiPathConnect||policy?.name==='allow_none')err(step,'A multi-path connection requires deny_none and grouping with a distinct count of the complete source key',{
      code:'multipath-connect-usage',end:step.end,
      reason:'组合多路径关系 '+declared!.symbol+' 会沿多条路径扇出，不能直接作为普通 connect 使用。',
      suggestion:'若仅需按目标条件筛选来源行，请改用 filter(exists('+(step.navHint??'node->role')+', ...))；若需按目标分组计数，请用 connect(deny_none(...)) 后按目标 group_by 并对来源完整键 count_distinct。'
     });
     if(from.path[0]!==n.start.path[0])throw new Fault('Multi-path relation requires the source as the query root',step.at);
    }
    if(a===undefined||b===undefined)err(step,'connect endpoints must be declared model nodes');
    const actualFrom=nodes[a!].dataset;
    const actualTo=nodes[b!].dataset;
    const r=unionHit||isMultiPathConnect?declared!:relationForEndpoints(model!,declared!,actualFrom.id,actualTo.id);
    if(!r&&step.name==='connect'){
     const publishedDatasets=Object.values(model!.datasets);
     const datasetSymbol=(id:string)=>publishedDatasets.find(dataset=>dataset.id===id)?.symbol??id;
     const candidates=[...new Set([...Object.values(model!.relations??{}),...model!.inheritedRelations??[]]
      .filter(candidate=>candidate.from===actualFrom.id&&candidate.to===actualTo.id)
      .map(candidate=>candidate.inherited_from??candidate.symbol))].sort();
     err(step,'Relation '+declared!.symbol+' does not match the declared '+step.name+' endpoints',{
      code:'relation-endpoint-mismatch',
      end:step.end,
      reason:'实际端点为 '+actualFrom.symbol+' → '+actualTo.symbol+
       '。该关系要求 '+datasetSymbol(declared!.from)+' → '+datasetSymbol(declared!.to)+'。',
      suggestion:relationForEndpoints(model!,declared!,actualTo.id,actualFrom.id)
       ?'该关系的两个端点写反了。请依次传入 '+to.path[0]+'、'+from.path[0]+'。'
       :[virtualEndpointSuggestion(model!,declared!,actualFrom,declared!.from),
       virtualEndpointSuggestion(model!,declared!,actualTo,declared!.to)].filter(Boolean).join(' ')||(candidates.length
       ?'按业务含义选择连接实际端点的已发布关系 '+candidates.join('、')+'，或按原关系声明的顺序传入对应节点。'
       :'按原关系声明的 from/to 顺序传入对应节点，或查找连接实际端点的已发布关系。')
     });
    }
    if(step.name==='exists'){
     const minimum=minimumMatches(minCount);
     if(step.slot)existenceSlots.set(step.slot,existenceIndex);
     existenceIndex++;
     const builtPredicate=expression(predicate);
     warnNullableNegation(builtPredicate,currentPresence(),currentOutputNulls,predicate.at);
     steps.push({kind:'exists',...(step.parentFrom===undefined?{}:{parent:step.parentFrom?a!:b!}),...(step.slot?{embedded:true}:{}),relation:r??declared!,from:a!,to:b!,predicate:builtPredicate,...(minimum?{minCount:minimum}:{})});
    }
    else {
     const presence=currentPresence();
     const forward=presence.has(a!);
     const cardinality=forward?r!.toCardinality:r!.fromCardinality;
     const hasAbsentUnionMember=!!unionHit&&unionHit.edge.members.some(m=>m.absent);
     const optionalConnect=presence.get(forward?a!:b!)||cardinality==='Optional'||cardinality==='Many0'||hasAbsentUnionMember;
     if(!policy&&optionalConnect){
      const navTarget=step.navHint??declared!.symbol;
      warn({
       at:relation.at,end:relation.end,code:'optional-connect',expression:navTarget,
       message:'Connection may have no match; defaults to inner_join (deny_none)',
       reason:'关系 '+declared!.symbol+' 沿本次方向可能未匹配，当前对端基数为 '+cardinality+'。默认按 inner_join（deny_none）排除未匹配行。',
       suggestion:step.navHint
        ?'connect(deny_none('+step.navHint.replace(/ as .*$/,'')+')'+(step.navHint.includes(' as ')?' as '+step.navHint.split(' as ')[1]:'')+') 显式确认排除未匹配行；connect(allow_none(...)) 保留未匹配行。'
        :'connect(deny_none('+navTarget+')) 显式确认排除未匹配行；connect(allow_none('+navTarget+')) 保留未匹配行。'
      });
     }
     steps.push({kind:'connect',relation:r!,from:a!,to:b!,...(policy?.name==='allow_none'?{allowMissing:true}:policy?.name==='deny_none'||optionalConnect||isMultiPathConnect?{required:true}:{})});
    }
   }else if(step.name==='cast_as'){
    const [target]=step.args;
    if(step.args.length!==1||target.k!=='ref'||target.path.length!==1)err(step,'cast_as requires a published model type symbol');
    const symbol=target.path[0];
    if(!(model!.castTargets?.has(symbol)??Object.hasOwn(model!.types??{},symbol)))err(target,'Unknown published cast target '+symbol,{
     code:'unknown-cast-target',end:target.end,
     reason:symbol+' 不是已发布的公共抽象类型（AbstractDataset），不能作为 union_all! 的对齐目标。',
     suggestion:'若只是合并同一具体数据集的多个筛选条件，请直接用 filter(cond1 || cond2)；跨多类数据集并集请传入 info 中发布的 AbstractDataset 公共类型。'
    });
    const sources=model!.castTargets?.get(symbol)?.sources;
    const root=aliases.get(n.start.path[0])!;
    const current=step.current?aliases.get(step.current.path[0]):undefined;
    // Preserve source alignment for existing branches that join only to filter.
    const usePeer=current!==undefined&&current!==root&&(!step.unionAlignment||!sources?.includes(nodes[root].dataset.symbol));
    const source=nodes[usePeer?current:root]?.dataset;
    if(usePeer&&modelPresence(root,pair,steps,nodes.length).get(current))
     err(step.branch??step,'Union alignment requires a matched endpoint; the selected node can be absent',{code:'union-alignment',end:step.end});
    if(step.unionAlignment&&sources&&source&&!sources.includes(source.symbol)){
     const subsets=[...model!.virtualSubDatasets?.values()??[]].filter(subset=>subset.parent===source.id);
     const members=Object.values(model!.datasets).filter(dataset=>sources.includes(dataset.symbol)&&subsets.some(s=>s.dataset===dataset.id));
     err(step.branch,'Dataset '+source.symbol+' cannot align to '+symbol,{
      code:'union-alignment',end:step.end,reason:source.symbol+' 未发布到公共类型 '+symbol+' 的映射。',
      ...(members.length?{suggestion:'该类型已发布的子集有 '+members.map(member=>member.symbol).join('、')+'。请核对所需范围。'}:{})
     });
    }
    const traits:Node[]=target.traits??[];
    if(traits.length){
     const member=[...model!.abstractDatasetUnions?.values()??[]].filter(u=>u.rowType===symbol)
      .flatMap(u=>u.members??[]).find(m=>m.dataset===source.id);
     requireTraits(traits,member,source.symbol,step.branch??target);
    }
    const keepKeys=Array.isArray(step.keepKeys)?step.keepKeys.map((entry:{name:string;value:Node})=>({name:entry.name,value:expression(entry.value)})):undefined;
    const castNulls=new Map<string,boolean>();
    const castTypes=new Map<string,Type>();
    for(const dim of model!.castTargets?.get(symbol)?.dimensions??[]){
     castNulls.set(dim.name,/^Option\(/.test(dim.type_name));
     const baseName=dim.type_name.replace(/^Option\((.*)\)$/,'$1');
     const t=baseName==='Instant'&&dim.wire_storage
      ?{...sharedTypes.Instant,wireStorage:dim.wire_storage,codec:instantWireCodec(dim.wire_storage==='EpochMillis'?'EpochMillis':'DateTimeUtc')}
      :model!.types?.[baseName]??sharedTypes[baseName];
     if(t)castTypes.set(dim.name,/^Option\(/.test(dim.type_name)?optional(t):t);
    }
    for(const k of keepKeys??[]){
     castNulls.set(k.name,isExprNullable(k.value,currentPresence(),currentOutputNulls));
     const t=exprOutputType(k.value);
     if(t)castTypes.set(k.name,t);
    }
    currentOutputNulls=castNulls;
    currentOutputTypes=castTypes;
    steps.push({kind:'cast_as',target:symbol,
     traits:traits.filter(term=>!term.optional).map(term=>term.path[0]),
     optionalTraits:traits.filter(term=>term.optional).map(term=>term.path[0]),...(usePeer?{node:current}:{}),...(keepKeys?.length?{keepKeys}:{})});
   }else if(branches&&['group_by','project'].includes(step.name)){
    const [record]=step.args;
    if(step.name==='group_by'&&step.args.length===1&&record.k==='ref'&&record.path.length===1&&record.path[0]==='out'){
     lastGroupKeyExprs=new Map();
     const args=(record.identityScope??[]).map((name:string)=>({kind:'output' as const,name}));
     const value:QueryExprType={kind:'call',name:'identity',args};
     modelLocations.set(value,record);
     steps.push({kind:'group_by',value});
     continue;
    }
    if(step.args.length!==1||record.k!=='object')err(step,step.name+' requires a record');
    const fields:Record<string,QueryExprType>=Object.create(null);
    const afterGroupBy=step.name==='project'&&steps.at(-1)?.kind==='group_by';
    const nextGroupKeyExprs=step.name==='group_by'?new Map<string,string>():lastGroupKeyExprs;
    const groupKey=(value:Node):QueryExprType=>{
     if(n.input&&n.input.kind!=='union_all'&&value.dimensionNullKey){
      const call:QueryExprType={kind:'call',name:value.name,args:value.args.map(expression)};
      modelLocations.set(call,value);
      return call;
     }
     return expression(value);
    };
    const aggregate=(value:Node):QueryExprType=>{
     const isAggCall=value.k==='call'&&['sum','avg','min','max','count','count_distinct','count_if'].includes(value.name);
     if(afterGroupBy&&!isAggCall){
      const matchedKey=lastGroupKeyExprs.get(exprAstKey(value));
      if(matchedKey!==undefined){
       const outRef:QueryExprType={kind:'output',name:matchedKey};
       modelLocations.set(outRef,value);
       return outRef;
      }
     }
     if(value.k==='call'&&value.name==='convert!'){
      const target=conversionTarget(value);
      const result:QueryExprType={kind:'convert',value:aggregate(value.args[0]),target:target.modelLogical??target.name!};
      modelLocations.set(result,value);
      return result;
     }
     if(value.k==='call'&&value.name==='case_when'){
      const cond=aggregate(predicatePolicy(value.args[0]));
      warnNullableNegation(cond,currentPresence(),currentOutputNulls,value.args[0].at);
      const call:QueryExprType={kind:'call',name:value.name,args:[cond,...value.args.slice(1).map(aggregate)]};
      modelLocations.set(call,value);
      return call;
     }
     if(value.k==='call'&&['or','unwrap_or','is_some','is_none','ratio','difference','growth_rate'].includes(value.name)){
      const call:QueryExprType={kind:'call',name:value.name,args:value.args.map(aggregate)};
      modelLocations.set(call,value);
      warnPredicateFallback(value,call);
      return call;
     }
     if(value.k==='unary'&&hasAggregate(value)){
      const unary:QueryExprType={kind:'unary',op:value.op,value:aggregate(value.value)};
      modelLocations.set(unary,value);
      return unary;
     }
     if(value.k==='binary'&&hasAggregate(value)){
      const arithmetic:QueryExprType={kind:'binary',op:value.op,left:aggregate(value.left),right:aggregate(value.right)};
      modelLocations.set(arithmetic,value);
      return arithmetic;
     }
     if(value.k==='call'&&['sum','avg','min','max','count','count_distinct','count_if'].includes(value.name)){
      if(steps.at(-1)?.kind!=='group_by')return expression(value);
      if(value.name==='count'?value.args.length>1:value.args.length!==1)
       err(value,'Invalid number of arguments to '+value.name);
      const args=value.name==='count_if'?value.args.map(predicatePolicy):value.args;
      const call:QueryExprType={kind:'call',name:value.name,args:args.map(expression)};
      if(value.name==='count_if')warnNullableNegation(call.args[0],currentPresence(),new Map([...preGroupOutputNulls,...currentOutputNulls]),value.args[0].at);
      modelLocations.set(call,value);
      return call;
     }
     return expression(value);
    };
    settle(record.fields,({name,value}:Node)=>{
     if(Object.hasOwn(fields,name))err(value,'Duplicate field '+name);
     const operand=nullPolicy(value);
     if(operand?.k==='object')err(operand,'Expected a single projected column, not a key record');
     if(step.name==='group_by'&&!operand&&value.k==='call'&&value.name==='fixed_bucket')
      err(value,'fixed_bucket returns an optional key. Use deny_none to exclude missing and out-of-window rows or allow_none to group them together');
     if(step.name==='group_by'){
      const astKey=exprAstKey(operand??value);
      if(!nextGroupKeyExprs.has(astKey))nextGroupKeyExprs.set(astKey,name);
     }
     const inner=step.name==='project'?aggregate(operand??value):groupKey(operand??value);
     if(operand&&value.name==='deny_none'){
      const required:QueryExprType={kind:'call',name:'deny_none',args:[inner]};
      modelLocations.set(required,value);
      fields[name]=required;
     }else fields[name]=inner;
    });
    if(step.name==='group_by'){
     preGroupOutputNulls=new Map(currentOutputNulls);
     lastGroupKeyExprs=nextGroupKeyExprs;
    }else{
     lastGroupKeyExprs=new Map();
    }
    const nextNulls=new Map<string,boolean>();
    const nextTypes=new Map<string,Type>();
    for(const [name,expr] of Object.entries(fields)){
     nextNulls.set(name,isExprNullable(expr,currentPresence(),currentOutputNulls));
     const t=exprOutputType(expr);
     if(t)nextTypes.set(name,t);
    }
    currentOutputNulls=nextNulls;
    currentOutputTypes=nextTypes;
    steps.push({kind:step.name==='group_by'?'group_by':'project',value:{kind:'record',fields}});
   }else if(branches&&step.name==='filter'){
    const [authored]=step.args;
    if(step.args.length!==1)err(step,'filter requires one expression');
    // predicatePolicy has already lowered both null policies to Boolean
    // fallbacks. Recover the wire policy from that single representation.
    const fallback=authored.k==='call'&&authored.name==='unwrap_or'&&authored.args.length===2
     ?authored.args[1]:undefined;
    const policy=fallback?.k==='literal'&&fallback.literal==='Bool'
     ?(fallback.value?'allow_none':'deny_none'):undefined;
    const relative=policy?authored.args[0]:authored;
    if(relative.k==='binary'&&relative.right.k==='call'&&['avg','sum','min','max'].includes(relative.right.name)){
     const left=expression(relative.left);
     if(left.kind!=='output')err(relative.left,'Relative filter requires a projected result column');
     const args:QueryExprType[]=relative.right.args.map((arg:Node)=>expression(arg));
     if(![1,2].includes(args.length)||args.some(arg=>arg.kind!=='output'))
      err(relative.right,`Use ${relative.right.name}(column) or ${relative.right.name}(column, partition_key) with projected columns`);
     const comparison:QueryExprType={kind:'binary',op:relative.op,left,right:{kind:'call',name:relative.right.name,args}};
     modelLocations.set(comparison,relative);
     const built:QueryExprType=policy?{kind:'call',name:policy,args:[comparison]}:comparison;
     warnNullableNegation(built,currentPresence(),currentOutputNulls,authored.at);
     steps.push({kind:'filter',predicate:built});
    }else{
     const built=expression(authored);
     warnNullableNegation(built,currentPresence(),currentOutputNulls,authored.at);
     steps.push({kind:'filter',predicate:built});
    }
   }else if(['filter','project'].includes(step.name)){
    if(step.args.length!==1)err(step,step.name+' requires one expression');
    let value:QueryExprType;
    try{value=expression(step.args[0]);}
    catch(error){
     if(step.name!== 'filter')throw error;
     finding(error);
     invalidPredicate=true;
     continue;
    }
    if(step.name==='filter'){
     const checkNullFilter=(predicate:QueryExprType|undefined):void=>{
      if(!predicate)return;
      if(predicate.kind==='binary'&&['&&','||'].includes(predicate.op)){
       checkNullFilter(predicate.left);checkNullFilter(predicate.right);return;
      }
      if(predicate.kind==='unary'&&predicate.op==='!'){checkNullFilter(predicate.value);return;}
      if(predicate.kind==='call'&&predicate.name==='unwrap_or'){checkNullFilter(predicate.args[0]);return;}
      if(predicate.kind!=='call'||!['is_some','is_none'].includes(predicate.name))return;
      const [operand]=predicate.args;
      if(operand?.kind==='member'&&operand.member.kind==='dimension'&&operand.member.capabilities?.filters.length===0&&!operand.member.capabilities.projectable){
       const node=modelLocations.get(predicate)??step.args[0];
       const label=nodes[operand.node].dataset.symbol+'::'+operand.member.symbol;
       err(node,'Dimension '+label+' does not support filtering',{
        code:'model-filter-operation',end:node.end,
        reason:label+' 未发布筛选操作。',
       });
      }
     };
     checkNullFilter(value);
     warnNullableNegation(value,currentPresence(),currentOutputNulls,step.args[0].at);
     steps.push({kind:'filter',predicate:value});
    }else{
     if(value.kind==='record'){
      const nextNulls=new Map<string,boolean>();
      const nextTypes=new Map<string,Type>();
      for(const [name,expr] of Object.entries(value.fields)){
       nextNulls.set(name,isExprNullable(expr,currentPresence(),currentOutputNulls));
       const t=exprOutputType(expr);
       if(t)nextTypes.set(name,t);
      }
      currentOutputNulls=nextNulls;
      currentOutputTypes=nextTypes;
     }
     steps.push({kind:'project',value});
    }
   }else if(step.internal&&step.name==='identity_group'){
    const value=step.args[0];
    if(step.args.length!==1||value.k!=='ref'||value.path.length!==1||!aliases.has(value.path[0]))err(step,'group_by requires a bound model node');
    steps.push({kind:'group_by_identity',node:aliases.get(value.path[0])!});
   }else if(['top_per','wide_per','truncate_per'].includes(step.name)){
    if(!branches)err(step,'Remote partition ranking requires named result columns',{
     code:'remote-partition-input',end:step.end,
     suggestion:'先用 project 投影分区键、排序键和所需列，再对投影结果调用 '+step.name+'。见 ops::'+step.name+'。'
    });
    const column=(value:Node)=>{
     const expr=expression(value);
     if(expr.kind!=='output')return err(value,step.name+' requires projected columns');
     return expr.name;
    };
    const literalOffset=step.args.slice(1).findIndex((arg:Node)=>arg.k==='literal');
    const countIdx=literalOffset>=0?1+literalOffset:-1;
    const count=countIdx>=0?step.args[countIdx]:undefined;
    if(step.args.length<3||countIdx<2||!count||count.k!=='literal'||!Number.isInteger(count.value)||count.value<1||count.value>MAX_TOP_ROWS||step.args.slice(countIdx+1).some((arg:Node)=>arg.k==='literal'))err(step,step.name+' requires partition keys, ordering, a static count in 1..'+MAX_TOP_ROWS+', and optional stability tie-breakers',{
     code:'partition-signature',end:step.end,
     reason:'签名格式为 rows |> '+step.name+'(分区, 业务排序..., 每组行数[, 稳定次键...])；每组行数面向业务排名取前 N。',
     suggestion:'用法：rows |> '+step.name+'({key: rows.col}, desc(rows.metric), 5, asc(rows.id))。见 ops::'+step.name+'。'
    });
    const partition=step.args[0];
    const byIdentity=partition.k==='ref'&&partition.path.length===1&&partition.path[0]==='out';
    if(!byIdentity&&partition.k!=='object'){
     const expression=expressionHint(partition);
     const field=partition.k==='ref'&&partition.path[0]==='out'&&partition.path.length===2?partition.path[1]:undefined;
     const replacement=typeof field==='string'&&/^[A-Za-z_][A-Za-z0-9_]*$/.test(field)&&expression
      ?`{${field}: ${expression}}`:undefined;
     err(partition,step.name+' requires a named partition object or an identity binding as its first argument',{
      code:'partition-keys',end:partition.end,expression,
      suggestion:replacement?'将第一个参数改为 '+replacement+'，保留原有排序、每组行数和次键。'
       :'用命名分区对象（例如 {key: $.device}），或直接传入当前可推导完整身份的绑定。见 ops::'+step.name+'。'
     });
    }
    const keys=byIdentity?(partition.identityScope??[]):settle(fieldsOf(partition),field=>column(field.value));
    if(!byIdentity&&!keys.length)err(partition,step.name+' requires at least one partition key',{
     code:'partition-keys',end:partition.end,
     suggestion:'传入模型节点绑定或命名键对象，例如 '+step.name+'({key: rows.col}, desc(rows.metric), 5, asc(rows.id))。'
    });
    const parsePartitionTerm=(term:Node)=>{
     if(term.k!=='call'||!['asc','desc'].includes(term.name)||term.args.length!==1)err(term,step.name+' ordering requires asc/desc terms',{
      code:'partition-order',end:term.end,
      reason:'第一个参数指定分区，中间是排序项，随后是每组行数，末尾可选稳定次键排序项。',
      suggestion:'分区使用一个身份绑定（rows）或命名列对象（{key: rows.col}），例如 rows |> '+step.name+'({key: rows.col}, desc(rows.metric), 5, asc(rows.id))。见 ops::'+step.name+'。'
     });
     return {direction:term.name==='desc'?'Desc' as const:'Asc' as const,column:column(term.args[0])};
    };
    const terms=settle(step.args.slice(1,countIdx),parsePartitionTerm);
    const tieBreak=settle(step.args.slice(countIdx+1),parsePartitionTerm);
    if(step.name==='truncate_per'){
     currentOutputNulls.set('partition_total_count',false);
     currentOutputNulls.set('partition_fetched_count',false);
    }else if(step.name==='wide_per'){
     const wideNulls=new Map<string,boolean>();
     for(const k of keys)wideNulls.set(k,currentOutputNulls.get(k)??false);
     for(const [col,isNull] of currentOutputNulls){
      if(keys.includes(col))continue;
      for(let i=1;i<=count.value;i++)wideNulls.set(`${col}_${i}`,isNull||count.value>1);
     }
     currentOutputNulls=wideNulls;
    }
    steps.push({kind:step.name==='wide_per'?'wide_per':'top_per',keys,terms,...(tieBreak.length?{tieBreak}:{}),...(byIdentity?{byIdentity:true}:{}),count:count.value,countRows:step.name==='truncate_per'});
   }else if(step.name==='order_by'){
    if(!step.args.length)err(step,'order_by requires an ordering');
    const terms=settle(step.args,(term:Node)=>{
     if(term.k!=='call'||!['asc','desc'].includes(term.name)||term.args.length!==1)err(term,'Use asc/desc with a model member or projected field',{
      code:'order-by-direction',end:term.end,
      reason:'order_by 的每个排序键都必须显式包上 asc(...) 或 desc(...)。',
      suggestion:'例如 order_by(desc($.value), asc($.id))。'
     });
     return {direction:term.name==='desc'?'Desc' as const:'Asc' as const,value:expression(term.args[0])};
    });
    steps.push({kind:'order_by',terms});
   }else if(step.name==='pivot'){
    const followedByViewport=step===n.steps.at(-2)&&n.steps.at(-1)?.name==='fit_to_view';
    if(step!==n.steps.at(-1)&&!followedByViewport)err(step,'pivot must be terminal or followed by fit_to_view()');
    const [options]=step.args;
    if(step.args.length!==1||options.k!=='object')err(step,'pivot requires a record of axis projections and budgets');
    const fields=new Map<string,Node>(options.fields.map((field:Node)=>[field.name,field.value]));
    const rank=fields.get('rank_columns');
    const maxRowsField=fields.get('max_rows');
    if(maxRowsField)err(maxRowsField,'pivot does not accept max_rows',{
     code:'pivot-max-rows-removed',end:maxRowsField.end,
     reason:'静态 pivot 固定上限为 '+MAX_RESULT_ROWS+' 行，无需也不能手动指定 max_rows。',
     suggestion:'删除 max_rows 参数；若索引点数可能超过 '+MAX_RESULT_ROWS+'，请在 pivot(...) 后接 |> fit_to_view()（用于 LineChart 滑窗缩放）。'
    });
    const hasMaxColumns=fields.has('max_columns');
    const required=['index','columns','values'];
    const allowed=new Set(['index','columns','values','max_columns','rank_columns']);
    const missing=required.filter(key=>!fields.has(key));
    const unexpected=[...fields.keys()].filter(key=>!allowed.has(key));
    const expectedSize=required.length+(hasMaxColumns?1:0)+(rank?1:0);
    if(missing.length||unexpected.length||fields.size!==expectedSize||options.fields.length!==expectedSize){
     const duplicates=options.fields.map((field:Node)=>field.name).filter((key:string,i:number,names:string[])=>names.indexOf(key)!==i);
     const details=[
      missing.length?'missing '+missing.join(', '):'',
      unexpected.length?'unknown '+unexpected.join(', '):'',
      duplicates.length?'duplicate '+[...new Set(duplicates)].join(', '):''
     ].filter(Boolean);
     err(options,'Invalid pivot options ('+details.join('; ')+')',{
      suggestion:'index、columns 和 values 均使用 $.字段 选择当前输入的投影列；max_columns（1..'+MAX_PIVOT_COLUMNS+'，默认 '+MAX_PIVOT_COLUMNS+'）与 rank_columns 为可选项；无需也不能指定 max_rows'
     });
    }
    const axis=(key:string)=>{
     const field=fields.get(key);
     if(field?.k!=='projection'||field.path.length!==1||field.path[0].endsWith('?')){
      return err(field??options,'pivot '+key+' requires a direct projected field selector of the form $.field',{
       suggestion:key==='values'?'先按行轴和系列键 group_by，在 project 中投影聚合值，再用 $.列名 选择该列。':undefined
      });
     }
     return field.path[0];
    };
    const budget=(key:'max_columns')=>{
     const field=fields.get(key);
     if(field?.k!=='literal'||!Number.isInteger(field.value)||field.value<1||field.value>MAX_PIVOT_COLUMNS)
      return err(field??options,'pivot max_columns exceeds expression limit (1..'+MAX_PIVOT_COLUMNS+')',{
       code:'pivot-columns-bound',end:(field??options).end,
       reason:'多线图表与透视宽表最多同时清晰表达 '+MAX_PIVOT_COLUMNS+' 条序列。',
       suggestion:'按业务范围筛选对象、改用长表配合 order_by(...) |> fit_to_view()，或在任务明确要求排名时使用 rank_columns 选出前 N 条序列；若业务范围本身超出能力边界，如实说明。'
      });
     return field.value;
    };
    const index=axis('index'),columns=axis('columns'),values=axis('values');
    if(rank){
     const [score,tie]=rank.items??[];
     const selects=(node:Node|undefined,field:string)=>node?.k==='projection'&&node.path.length===1&&node.path[0]===field;
     const metric=score?.args?.[0];
     const rankInput=metric?.args?.[0];
     if(metric?.k==='call'&&metric.name==='window_measure'&&metric.args.length===1&&
        rankInput?.k==='call'&&rankInput.name==='avg'&&rankInput.args.length===1&&selects(rankInput.args[0],values)){
      err(rankInput,'window_measure requires the projected value field directly',{
       code:'pivot-window-measure-input',end:rankInput.end,
       reason:'window_measure 复用投影列的聚合定义，按序列在完整窗口内重新计算。',
       suggestion:'把 '+expressionHint(metric)+' 改为 window_measure($.'+values+')。若要按整窗采样均值排名，在 project 中用 avg(采样列) 定义 '+values+'。'
      });
     }
     if(rank.k!=='array'||rank.items.length!==2||score.k!=='call'||score.name!=='desc'||score.args.length!==1||
      metric?.k!=='call'||!['sum','window_measure','first_last_decline'].includes(metric.name)||metric.args.length!==1||!selects(metric.args[0],values)||
      tie.k!=='call'||tie.name!=='asc'||tie.args.length!==1||!selects(tie.args[0],columns)){
      err(rank,'Use rank_columns: [desc(sum($.'+values+')), asc($.'+columns+')] or rank_columns: [desc(window_measure($.'+values+')), asc($.'+columns+')] or rank_columns: [desc(first_last_decline($.'+values+')), asc($.'+columns+')] to select the top max_columns keys across the full window');
     }
    }
    const pivotOptions={index,columns,values,...(!followedByViewport?{max_rows:MAX_RESULT_ROWS}:{}),max_columns:hasMaxColumns?budget('max_columns'):MAX_PIVOT_COLUMNS,
     ...(rank?{rank_columns:rank.items[0].args[0].name==='window_measure'?'WindowMeasureDescKeyAsc' as const:rank.items[0].args[0].name==='first_last_decline'?'FirstLastDeclineDescKeyAsc' as const:'SumDescKeyAsc' as const}:{})};
    options.modelPivotOptions=pivotOptions;
    modelLocations.set(pivotOptions,options);
    steps.push({kind:'pivot',options:pivotOptions});
   }else if(step.name==='lookup_identity'&&n.input?.kind==='lookup_identity'){
    const [identity,domain,label]=step.args;
    if(step.args.length!==3||label?.k!=='literal'||typeof label.value!=='string')
     err(step,'Use lookup_identity(result.id, result.domain, "label_column")');
    const id=expression(identity),kind=expression(domain);
    if(id.kind!=='output'||kind.kind!=='output')err(step,'lookup_identity requires projected identity and domain columns');
    if(id.kind==='output'&&kind.kind==='output'){currentOutputNulls.set(label.value,true);steps.push({kind:'lookup_identity',identity:id.name,domain:kind.name,label:label.value});}
   }else if(step.name==='distinct'&&branches){
    steps.push({kind:'distinct'});
   }else if(step.name==='count_distinct'){
    const [value]=step.args;
    if(step.args.length!==1)err(step,'Remote count_distinct requires a projected column');
    const column=expression(value);
    if(column.kind!=='output')return err(value,'Remote count_distinct requires a projected column');
    steps.push({kind:'count_distinct',column:column.name});
   }else if(step.name==='nth'){
    const [position]=step.args;
    if(step.args.length!==1||position.k!=='literal'||!Number.isSafeInteger(position.value)||position.value<1)
     err(step,'nth requires a positive integer position, starting at 1');
    steps.push({kind:'nth',count:position.value});
   }else if(step.name==='truncate'){
    err(step,'truncate has been removed',{
     code:'truncate-removed',end:step.end,
     reason:'不再支持静态截断算子 truncate(N)；大结果集不应由查询手动截断。',
     suggestion:'浏览有序明细或长列表请改用 order_by(...) |> fit_to_view()（自动按视口展示并报告精确总数）；业务排名取前 N 请改用 order_by(...) |> top(N)（N <= 100）。'
    });
   }else if(step.name==='top'){
    if(!step.args.length||step.args[0].k!=='literal'||!Number.isInteger(step.args[0].value)||step.args[0].value<1||step.args[0].value>MAX_TOP_ROWS)
     err(step,'top requires a static integer 1..'+MAX_TOP_ROWS+' followed by optional asc/desc tie-breakers',{
      code:'top-bound',end:step.end,
      reason:'top(N) 仅用于业务排名（Top N）；长明细列表超出排名算子的表达范围。',
      suggestion:'浏览有序明细或长列表请改用 order_by(...) |> fit_to_view()（自动按视口分页并报告精确总数）；请勿为了过检静默截短用户要求的业务范围。'
     });
    const tieBreak=settle(step.args.slice(1),(term:Node)=>{
     if(term.k!=='call'||!['asc','desc'].includes(term.name)||term.args.length!==1)err(term,'top tie-breakers require asc/desc with a model member or projected field');
     return {direction:term.name==='desc'?'Desc' as const:'Asc' as const,value:expression(term.args[0])};
    });
    steps.push({kind:'take',count:step.args[0].value,checkTie:true,...(tieBreak.length?{tieBreak}:{})});
   }else if(step.name==='fit_to_view'){
    if(step!==n.steps.at(-1))err(step,'fit_to_view() must be the final query operation');
    if(step.args.length!==0)err(step,'fit_to_view() takes no arguments; viewport size is governed automatically by the consuming component');
    steps.push({kind:'viewport'});
   }else if(step.name==='group_by'){
    err(step,'group_by requires named keys or a bound identity with a grouped projection',{
     code:'remote-group-by-composition',end:step.end,
     suggestion:'用 group_by({键: 来源.字段}) 声明分组键，或用 group_by(已绑定的身份)，随后用 project 声明结果列。'
    });
   }else err(step,'Unsupported model query operation '+step.name);
   for(const added of steps.slice(before))modelLocations.set(added,step);
  }
  if(invalidPredicate)throw new UpstreamTypeUnavailable();
  let input:IntentType['source'];
  if(!branches)input={kind:'scan',nodes,root:pair?.left??aliases.get(n.start.path[0])!,pair};
  else if(n.input.kind==='identity_join'){
   if(branches.length!==2)return err(n,'Identity join needs exactly two input relations');
   input={kind:'identity_join',inputs:[branches[0],branches[1]]};
  }else if(n.input.kind==='regroup'||n.input.kind==='lookup_identity'){
   if(branches.length!==1)return err(n,'Expected one input relation');
   input={kind:n.input.kind,inputs:[branches[0]]};
  }else input={kind:'union_all',inputs:branches};
  const intent:IntentType={source:input,steps:steps.map((step,i)=>{
   const result={...step,id:'step_'+i},origin=modelLocations.get(step);
   if(origin)modelLocations.set(result,origin);
   return result;
  })};
  modelLocations.set(intent,n);
  intentNullability.set(intent,currentOutputNulls);
  intentColumnTypes.set(intent,currentOutputTypes);
  return intent;
 }
 function constant(n:Node|undefined,fields?:Record<string,Type>,path='option'):any{
  if(!n)return err({k:'literal',at:0},'Expected a previously declared static option');
  if(n.k==='literal')return n.value;
  if(n.k==='unary'&&n.op==='-')return -constant(n.value,fields,path);
  if(n.k==='binary'&&['+','-','*'].includes(n.op)){const a=constant(n.left,fields,path),b=constant(n.right,fields,path);if(typeof a==='number'&&typeof b==='number')return n.op==='+'?a+b:n.op==='-'?a-b:a*b;}
  if(n.k==='call'&&['milliseconds','seconds','minutes','hours','days'].includes(n.name)&&n.args.length===1){
   const count=constant(n.args[0],fields,path);
   const factors:Record<string,number>={milliseconds:1,seconds:1000,minutes:60000,hours:3600000,days:86400000};
   return scaleDuration(count,factors[n.name],n.name);
  }
  // Builtins may probe staticness of dynamic arguments; only presentation options publish findings.
  if(n.k==='object'){const evaluate=(f:Node)=>[f.name,constant(f.value,fields,path+'.'+f.name)];return Object.fromEntries(fields?settle(n.fields,evaluate):n.fields.map(evaluate));}
  if(n.k==='array'){const evaluate=({item,index}:{item:Node;index:number})=>constant(item,fields,path+'['+index+']'),items=n.items.map((item:Node,index:number)=>({item,index}));return fields?settle(items,evaluate):items.map(evaluate);}
  if(n.k==='projection'){if(!fields)return err(n,'$.field requires an input row context');const type=checkedProjection(n,{kind:'schema',fields});if(n.path.length>1)fields[n.path.join('.')]=type;return n.path.join('.');}
  if(n.k==='ref'){
   const v=variant(n);if(v)return Object.freeze({[Symbol.for('dari.enum')]:true,enum:v.type.name,variant:v.name});
   if(failed.has(n.path[0]))throw new UpstreamTypeUnavailable();
   const binding=p.bindings.get(n.path[0]);
   if(!binding)err(n,'Unknown static option '+expressionHint(n)+' in '+path,{code:'static-option',reason:'配置中的裸标识被解释为已声明的静态绑定，不是数据列名',suggestion:fields&&n.path.length===1&&Object.hasOwn(fields,n.path[0])?'字段选择写 $.'+n.path[0]+'；列名配置也可写 '+JSON.stringify(n.path[0]):'文本配置加双引号；字段选择写 $.字段名；静态绑定需先声明'});
   let value=constant(binding!.ast,fields,path);for(const key of n.path.slice(1)){if(value==null||!Object.hasOwn(value,key))err(n,'Unknown static option '+expressionHint(n)+' in '+path);value=value[key];}return value;
  }
  return err(n,'Expected a static presentation or builtin option');
 }
 function configObject(n:Node):Node {
  if(n.k==='ref'&&n.path.length===1){const b=p.bindings.get(n.path[0]);if(b)return configObject(b.ast);}
  return n;
 }
 function timeFormat(n:Node,type:Type,env:Record<string,Type>):{sample:TimeFormat;checked:{date_style?:TimeFormat['date_style'];time_zone?:Node}} {
  n=configObject(n);
  if(n.k!=='object')err(n,'Time format requires {time_zone: TimeZone, date_style: DateStyle::Date}');
  const sample:TimeFormat={},checked:{date_style?:TimeFormat['date_style'];time_zone?:Node}={};
  const seen=new Set<string>();
  for(const f of n.fields){
   if(seen.has(f.name))err(f,'Duplicate time format option '+f.name);seen.add(f.name);
   if(f.name==='time_zone'){
    const zoneType=infer(f.value,env);
    if(semantic(zoneType)!=='TimeZone'||zoneType.kind==='option')err(f.value,'time_zone requires a nonnullable TimeZone; use ctx.tz from context! or a prepared TimeZone value');
    checked.time_zone=f.value;sample.time_zone='UTC';
   }else if(f.name==='date_style'){
    const v=variant(f.value);
    if(v?.type.name!=='DateStyle')err(f.value,'date_style requires DateStyle::Date, DateStyle::DateTime or DateStyle::Time');
    checked.date_style=sample.date_style=v!.name as TimeFormat['date_style'];
   }else err(f,'Unknown time format option '+f.name);
  }
  try{validateTimeFormat(type,sample);}catch(e){err(n,(e as Error).message);}
  return {sample,checked};
 }
 function figureSpec(n:Node,fields:Record<string,Type>,owner:Node,env:Record<string,Type>,pivotAxes?:{axes:Record<string,string>;details:FaultDetails}):Record<string,unknown>{
  const object=configObject(n);
  if(object.k!=='object')return constant(n,fields,owner.name+'.spec');
  const formatFields=object.fields.filter((f:Node)=>f.name==='formats');
  if(formatFields.length>1)err(formatFields[1],'Duplicate presentation option formats');
  const spec=Object.fromEntries(settle(
   object.fields.filter((field:Node)=>!['formats','value_labels'].includes(field.name)),
   (field:Node)=>{
    const axis=pivotAxes&&Object.hasOwn(pivotAxes.axes,field.name)?pivotAxes.axes[field.name]:undefined;
    let value;
    try{value=constant(field.value,fields,owner.name+'.spec.'+field.name);}
    catch(error){
     if(axis&&error instanceof Fault)
      err(field.value,'Pivot LineChart '+field.name+' requires $.'+axis,pivotAxes!.details);
     throw error;
    }
    if(axis&&value!==axis)
     err(field.value,'Pivot LineChart '+field.name+' must use $.'+axis,pivotAxes!.details);
    return [field.name,value];
   }
  ));
  if(formatFields.length){
   const formats=configObject(formatFields[0].value);if(formats.k!=='object')err(formats,'formats requires field names mapped to time formats');
   const checked:Record<string,unknown>={},samples:Record<string,TimeFormat>={};
   settle(formats.fields,(f:Node)=>{
    if(!Object.hasOwn(fields,f.name))err(f,'Unknown format field '+f.name);
    if(Object.hasOwn(checked,f.name))err(f,'Duplicate format field '+f.name);
    const value=timeFormat(f.value,fields[f.name],env);checked[f.name]=value.checked;samples[f.name]=value.sample;
   });
   owner.checkedTimeFormats=checked;spec.formats=samples;
  }
  const labelFields=object.fields.filter((field:Node)=>field.name==='value_labels');
  if(labelFields.length>1)err(labelFields[1],'Duplicate presentation option value_labels');
  if(labelFields.length){
   const labels=configObject(labelFields[0].value);
   if(labels.k!=='object')err(labels,'value_labels requires field names mapped to lookup entries');
   const checked:Record<string,{entries:Node;fallback?:Node;keyColumn?:string;labelColumns?:string[];sameViewport?:boolean}>=Object.create(null);
   const ownerDataRef=owner.attrs?.find((a:Node)=>a.name==='data')?.value;
   const ownerDataName=ownerDataRef?.k==='ref'&&ownerDataRef.path.length===1?ownerDataRef.path[0]:undefined;
   for(const field of labels.fields){
    if(Object.hasOwn(checked,field.name))err(field,'Duplicate value_labels field '+field.name);
    const expression=field.value;
    const fallback=expression.k==='call'&&expression.name==='unwrap_or'?expression.args[1]:undefined;
    const lookup=fallback?expression.args[0]:expression;
    if(lookup.k!=='call'||lookup.name!=='lookup'||![2,3].includes(lookup.args.length)||
       lookup.args[0].k!=='projection'||constant(lookup.args[0],fields)!==field.name)
     err(expression,'Use $.'+field.name+'.lookup!(labels) for this display field');
    if(fallback&&(expression.args.length!==2||typeof constant(fallback)!=='string'))
     err(expression,'Display label fallback requires static String');
    const input=lookup.args[1];
    const table=input.k==='ref'&&input.path.length===1?p.bindings.get(input.path[0]):undefined;
    if(table?.type.kind==='unknown')continue;
    const isSelfData=input.k==='ref'&&input.path.length===1&&ownerDataName!==undefined&&input.path[0]===ownerDataName;
    if(table?.type.kind==='viewport'&&!isSelfData){
     err(input,'Display label table '+input.path[0]+' must be a bounded Table (use top(N)), not a Viewport (fit_to_view())',{
      code:'label-table-viewport',
      suggestion:'外部标签表须为有界 Table；若展示标签列已在当前组件数据中，直接引用组件自身 data 表（例如 $.id.lookup!('+ownerDataName+', ["name"])）。'
     });
     continue;
    }
    if(table?.type.kind==='table'||(table?.type.kind==='viewport'&&isSelfData)){
     const maxRows=table.result?.maxRows;
     if(!isSelfData&&(maxRows===undefined||maxRows>MAX_RESULT_ROWS))
      err(input,'Display label table '+input.path[0]+' requires a proven bound <= '+MAX_RESULT_ROWS+
       (maxRows===undefined?', but has no proven bound':', but has a bound of '+maxRows),{code:'presentation-bound'});
     const columns=table.type.inner?.fields;
     const selection=lookup.args[2];
     const labelColumns:unknown=selection?constant(selection):['label'];
     if(!Array.isArray(labelColumns)||!labelColumns.length||labelColumns.some(column=>typeof column!=='string'))
      return err(selection??input,'Display label columns require a nonempty list of column names');
     settle(labelColumns.map((column,index)=>({column,index})),({column,index})=>{
      const location=selection?.items?.[index]??selection??input;
      const actual=Object.hasOwn(columns??{},column)?columns![column]:undefined;
      if(!actual)return err(location,'Display label table '+input.path[0]+' has no column '+column);
      if(!same(present(actual),scalar('String')))err(location,'Display label column '+column+' requires String or Option(String); got '+show(actual));
     });
     const expected=present(fields[field.name]);
     const keyColumn=columns?.value?'value':field.name;
     if(!Object.hasOwn(columns??{},keyColumn))return err(input,'Display label table '+input.path[0]+' is missing key column value for '+field.name);
     if(!same(columns![keyColumn],expected))
      err(input,'Display label table '+input.path[0]+' key column '+keyColumn+' for '+field.name+' requires '+show(expected)+'; got '+show(columns![keyColumn]));
     checked[field.name]={entries:input,fallback,keyColumn,labelColumns,...(isSelfData&&table.type.kind==='viewport'?{sameViewport:true}:{})};
     continue;
    }
    if(lookup.args.length!==2)err(lookup,'Display label columns require a data table');
    const entries=configObject(input);
    const type=infer({
     ...lookup,args:[{k:'ref',path:[field.name],at:field.at},entries]
    },fields);
    if(!same(present(type),scalar('String')))err(field,'value_labels requires String labels');
    checked[field.name]={entries,fallback};
   }
   owner.checkedValueLabels=checked;
   spec.value_labels=Object.fromEntries(Object.keys(checked).map(key=>[key,{entries:[]} ]));
  }
  if(owner.name==='Table'&&spec.scales!==undefined){
   const source=configObject(object.fields.find((field:Node)=>field.name==='scales').value);
   if(source.k!=='object')err(source,'Table scales requires a record of numeric field conversions');
   for(const entry of source.fields){
    const key=entry.name,conversion=spec.scales[key],field=fields[key];
    const base=field&&present(field);
    let numeric:Type|undefined=base;
    while(numeric?.kind==='nominal')numeric=numeric.inner;
    if(!base||!['Int','Float'].includes(numeric?.name??''))
     err(entry,'Table scale requires an existing numeric field: '+key);
    if(!conversion||typeof conversion!=='object'||Array.isArray(conversion)||
     Object.keys(conversion).length!==2||typeof conversion.factor!=='number'||
     !Number.isFinite(conversion.factor)||conversion.factor<=0||
     typeof conversion.unit!=='string'||!conversion.unit.trim())
     err(entry,'Table scale requires a positive finite factor and a unit label');
    if(spec.value_labels&&typeof spec.value_labels==='object'&&Object.hasOwn(spec.value_labels,key))err(entry,'Table scale and value_labels cannot target the same field');
    const displayType={...base,presentation:{multiplier:conversion.factor,suffix:' '+conversion.unit}};
    fields[key]=field.kind==='option'?{...field,inner:displayType}:displayType;
   }
   delete spec.scales;
  }
  return spec;
 }
 function checkTableTotal(node:Node,data:Node){
    const binding=p.bindings.get(data.path[0])!;
    if(binding.ast.k!=='query')return;
    const columns:string[]=node.checkedSpec.columns??Object.keys(node.checkedFields);
    const terms:Node[]=binding.ast.steps.find((step:Node)=>step.name==='order_by')?.args??[];
    const projection=binding.ast.steps.find((step:Node)=>step.name==='project')?.args[0];
    const remoteOrder=terms.map(term=>{
     const key=term.args[0];
     const column=key.k==='ref'&&key.path.length===2
      ?key.path[0]==='out'?key.path[1]:projection?.fields?.find(
       (field:Node)=>field.value.k==='ref'&&field.value.path.join('.')===key.path.join('.')
      )?.name
      :undefined;
     return {key:column,direction:term.name};
    });
    const first=remoteOrder[0];
    if(first?.key!==undefined&&columns.includes(first.key))
     node.checkedSortHeader={column:first.key,direction:first.direction};
 }
 function pivotLineDetails(pivot:import('./model.ts').PivotOptions,dataName:string):FaultDetails{
  return {
   code:'pivot-line-axes',
   reason:'当前 Pivot 的横轴为 $.'+pivot.index+'，序列键为 $.'+pivot.columns+'，数值为 $.'+pivot.values+'。',
   suggestion:'使用 LineChart(data = '+dataName+') 自动沿用这三个字段，或在 spec 中显式声明 x、series 和 value。'
  };
 }
 function tree(n:Node,env:Record<string,Type>={},container:'answer'|'report'='answer'):Type{
  const activeContainer:'answer'|'report'=n.name==='Report'?'report':n.name==='Answer'?'answer':container;
  const contract=componentContract(n.name,p.host);
  const checked:CheckedTreeNode={at:n.at,name:n.name,contract,attributes:n.attrs.map((a:Node)=>({at:a.at,name:a.name}))};p.treeNodes.push(checked);
  const attributeType=(key:string,type:Type)=>{const attr=checked.attributes.find(a=>a.name===key);if(attr)attr.type=type;};
  if(n.invalid)throw new UpstreamTypeUnavailable();
  if(p.host&&n.name==='ColumnChart')err(n,'Unknown component '+n.name+'; available figure components: '+p.host.components.join(', '));
  const attrs:Record<string,Node>=Object.create(null);for(const a of n.attrs){if(Object.hasOwn(attrs,a.name))err(a,'Duplicate attribute '+a.name);attrs[a.name]=a.value;}
  function extractViewportSlice(spec:Record<string,any>,data:Binding,specNode:Node):{limit:number;offset:number}|undefined {
   if(Object.hasOwn(spec,'page_size')||Object.hasOwn(spec,'page'))
    err(specNode,'page_size and page are not configurable in spec; fit_to_view() automatically fits Table (10 rows by default) and charts automatically manage viewport/overview');
   if(!data.viewport)return undefined;
   const isBar=(n.name==='BarChart'||n.name==='GroupedBarChart')&&data.viewport.has_overview;
   return {limit:Math.min(data.viewport.max_limit,n.name==='Table'?10:(isBar?20:100)),offset:0};
  }
  function presentationBound(key:string,binding:Binding):Fault|undefined {
   if(key==='data'&&binding.viewport)return;
   const limit=presentationLimit(n.name,!!binding.pivot);
   const maxRows=binding.result?.maxRows;
   if(maxRows!==undefined&&maxRows<=limit)return;
   const ref=attrs[key],name=ref.path[0];
   const current=maxRows===undefined?'尚未证明行数上界':'已证明至多 '+maxRows+' 行';
   return new Fault(n.name+' input '+key+' ('+name+') requires a proven bound <= '+limit,ref.at,{
    code:'presentation-bound',
    reason:name+' '+current+'，此组件最多接收 '+limit+' 行',
    suggestion:binding.modelPlan!==undefined
     ?'调整远端节点 '+name+'：按任务口径聚合，或用 order_by(...) |> fit_to_view() 交给组件按视口滑窗展示（自动报精确总数），需要业务排名时用 order_by(...) |> top(n)'
     :'调整展现输入 '+name+'，按任务口径聚合，或在最后需要本地处理的节点排序并取所需条数'
   });
  }
  const pivotTable=n.name==='Table'&&attrs.data?.k==='ref'&&attrs.data.path.length===1
   ?p.bindings.get(attrs.data.path[0]):undefined;
  if(pivotTable?.pivot){
   if(pivotTable.viewport)err(attrs.data,'Pivot Table does not support fit_to_view(); use LineChart for windowed multi-series trends, or remove fit_to_view() for a static Pivot Table (up to '+presentationLimit('Table',true)+' rows)');
   if(n.children.length)err(n,'Table cannot have children');
   for(const key of Object.keys(attrs))if(!['data','spec',...Object.keys(commonAttributes)].includes(key))err(attrs[key],'Unknown Pivot Table attribute '+key);
   attributeType('data',pivotTable.type);
   const limit=presentationLimit('Table',true);
   const {max_rows,max_columns,rank_columns}=pivotTable.pivot;
   if((max_rows!==undefined&&max_rows>limit)||max_columns>MAX_PIVOT_TABLE_COLUMNS){
    const issues=[];
    if(max_rows!==undefined&&max_rows>limit)issues.push('Table input data ('+attrs.data.path[0]+') requires a proven bound <= '+limit+' (max_rows='+max_rows+')');
    if(max_columns>MAX_PIVOT_TABLE_COLUMNS)issues.push('Pivot Table allows at most '+MAX_PIVOT_TABLE_COLUMNS+' data columns (max_columns='+max_columns+')');
    const rowOverflow=max_rows!==undefined&&max_rows>limit;
    const colOverflow=max_columns>MAX_PIVOT_TABLE_COLUMNS;
    const suggestion=colOverflow
     ?(rank_columns?'按选线口径核对 max_columns（<= '+MAX_PIVOT_TABLE_COLUMNS+'）。':'全量透视超出列预算会失败。若任务要求排名选线，参见 ops::pivot 的 rank_columns。')
     :'收窄观察窗口或提高时间分桶粒度；多线趋势超过 '+limit+' 点时用 LineChart 配合 pivot(...) |> fit_to_view()，明细清单用长表配合 order_by(...) |> fit_to_view()。';
    err(attrs.data,issues.join(' / '),{code:'presentation-bound',
     reason:'表格的行列预算由 pivot 的 max_rows 和 max_columns 决定。',
     suggestion});
   }
   const fields={...pivotTable.type.inner!.fields!};
   const index=pivotTable.pivot.index,columnsField=pivotTable.pivot.columns;
   const options=attrs.spec?configObject(attrs.spec).fields??[]:[];
   for(const option of options){
    if(!['title','formats','value_labels'].includes(option.name))
     err(option,'Unknown Pivot Table option '+option.name+'; supported options are title, formats and value_labels');
    if(option.name==='formats'){
     for(const field of configObject(option.value).fields??[]){
      if(field.name!==index)err(field,'Pivot Table formats can only target the index field '+index);
     }
    }
    if(option.name==='value_labels'){
     for(const field of configObject(option.value).fields??[]){
      if(field.name!==index&&field.name!==columnsField)err(field,'Pivot Table value_labels can only target '+index+' or '+columnsField);
     }
    }
   }
   n.checkedFields=fields;
   const spec=attrs.spec?figureSpec(attrs.spec,fields,n,env):{};
   for(const key of Object.keys(spec))if(!['title','formats','value_labels'].includes(key))err(attrs.spec,'Unknown Pivot Table option '+key+'; supported options are title, formats and value_labels');
   if(spec.title!==undefined&&typeof spec.title!=='string')err(attrs.spec,'Table title requires static text');
   n.checkedSpec=spec;
   return {kind:'figure'};
  }
  if(p.host?.components.includes(n.name)){
   if(n.children.length)err(n,'Figure component cannot have children');
   const binding=(key:string)=>{
    const ref=attrs[key];
    if(ref?.k!=='ref'||ref.path.length!==1)err(ref??n,key+' requires a Table declaration reference');
    const data=p.bindings.get(ref.path[0]);
    if(!data&&failed.has(ref.path[0]))throw new UpstreamTypeUnavailable();
    if((data?.type.kind!=='table'&&!(key==='data'&&data?.type.kind==='viewport')&&!(key==='data'&&n.name==='LineChart'&&data?.type.kind==='pivot'))||data.type.inner?.kind!=='schema'){
     if(key==='data'&&data?.pivot)
      err(ref,n.name+' cannot use Pivot input',pivotLineDetails(data.pivot,ref.path[0]));
     err(ref,key+' requires Table(Schema) or a LineChart pivot');
    }
    attributeType(key,data!.type);return data!;
   };
   const checkpoint=diagnostics.checkpoint();
   const data=binding('data'),nodes=attrs.nodes?binding('nodes'):undefined,fields={...data.type.inner!.fields!};
   const pivotAxes=data.pivot?{
    axes:{x:data.pivot.index,series:data.pivot.columns,value:data.pivot.values},
    details:pivotLineDetails(data.pivot,attrs.data.path[0])
   }:undefined;
   const allowed=['data','nodes','spec',...(attrs.spec?[]:['x','value','series','title','style','layout','value_min','unit','x_label','value_label','formats','x_axis'])];
   settle(n.attrs,(attribute:Node)=>{
    if(!allowed.includes(attribute.name))
     err(attribute,'Unknown figure attribute '+attribute.name+' on '+n.name+'; chart configuration belongs in spec = {...}',pivotAxes?.details);
   });
   const dataBound=presentationBound('data',data);
   if(dataBound)finding(dataBound);
   if(nodes){const nodesBound=presentationBound('nodes',nodes);if(nodesBound)finding(nodesBound);}
   const specification=attrs.spec??{k:'object',at:n.at,fields:Object.entries(attrs).filter(([key])=>!['data','nodes'].includes(key)).map(([name,value])=>({k:'field',name,value,at:value.at}))};
   const spec=figureSpec(specification,fields,n,env,pivotAxes);
   const viewport=extractViewportSlice(spec,data,attrs.spec??n);
   if((n.name==='LineChart'||n.name==='AreaChart')&&data.viewport&&!data.pivot&&typeof spec.series==='string'){
    finding(new Fault(
     n.name+' with fit_to_view() does not support long-table series ('+spec.series+'); use pivot(...) |> fit_to_view() for multi-series windowed trends',
     attrs.spec?.at??n.at,
     {
      code:'viewport-long-table-series',
      reason:'长表多序列按平坦行号切分视口或分桶时，会混叠不同系列并截断后续系列',
      suggestion:'多序列长时序请改用 group_by({ts, series}) |> project(...) |> pivot({ index: ..., columns: ..., values: ..., max_columns: 10 }) |> fit_to_view()，再传入 LineChart（省略 spec.x/series/value）',
     },
    ));
   }
   if(pivotAxes)Object.assign(spec,pivotAxes.axes);
   try{p.host.checkFigure(n.name,spec,fields,nodes?.type.inner!.fields);}catch(e){finding(new Fault((e as Error).message,attrs.spec?.at??n.at));}
   if(diagnostics.hasErrors(checkpoint))throw new UpstreamTypeUnavailable();
   n.checkedSpec=spec;n.checkedFields=fields;
   if(viewport)n.checkedViewport=viewport;
   if(n.name==='Table')checkTableTotal(n,attrs.data);
   n.checkedPaths=Object.keys(fields).filter(key=>!Object.hasOwn(data.type.inner!.fields!,key)).map(key=>key.split('.'));return {kind:'figure'};
  }
  const signature=Object.fromEntries(Object.entries(builtinComponents).map(([name,c])=>[name,Object.keys(c.attributes)]));
  const optionalAttrs=Object.keys(commonAttributes);
  if(!Object.hasOwn(signature,n.name))err(n,'Unknown component '+n.name);
  settle(n.attrs,(attribute:Node)=>{if(!signature[n.name].includes(attribute.name)&&!optionalAttrs.includes(attribute.name))err(attribute,'Unknown attribute '+attribute.name+' on '+n.name);});
  for(const key of optionalAttrs)if(attrs[key]){if(attrs[key].k!=='literal'||typeof attrs[key].value!=='string')err(attrs[key],key+' requires static text');}
  if(n.name==='a'){if(attrs.href?.k!=='literal'||typeof attrs.href.value!=='string'||! /^(https?:|mailto:|#|\/)/.test(attrs.href.value))err(n,'Link href requires a static http, mailto, fragment or absolute path');}
  if(n.name==='Report'&&attrs.page){if(attrs.page.k!=='literal'||typeof attrs.page.value!=='string'||!['scroll','portrait','landscape'].includes(attrs.page.value))err(attrs.page,'Report page requires "scroll", "portrait" or "landscape"');}
  if(n.name==='Grid'&&attrs.cols){if(attrs.cols.k!=='literal'||typeof attrs.cols.value!=='number'||!Number.isInteger(attrs.cols.value)||attrs.cols.value<2||attrs.cols.value>4)err(attrs.cols,'Grid cols requires a static integer 2..4');}
  if(n.name==='Kpi'){
   if(attrs.label&&(attrs.label.k!=='literal'||typeof attrs.label.value!=='string'))err(attrs.label,'Kpi label requires static text');
   if(attrs.note&&(attrs.note.k!=='literal'||typeof attrs.note.value!=='string'))err(attrs.note,'Kpi note requires static text');
  }
  if(n.name==='UseValue'){
   if(attrs.precision){try{n.checkedPrecision=precision(constant(attrs.precision));}catch(e){err(attrs.precision,(e as Error).message);}}
   if(attrs.ref){
    if(attrs.ref.k!=='ref'||attrs.ref.path.some((key:unknown)=>typeof key!=='string'))err(attrs.ref,'UseValue requires a direct scalar reference',{code:'value-reference',reason:'tree! 只引用已准备好的标量，不执行计算或默认值处理',suggestion:'先用 data prepared = ... 准备结果，再写 UseValue(ref = prepared) 或 UseValue(ref = prepared.field)'});
    const t=infer(attrs.ref,env);attributeType('ref',t);let base=t;while(base.kind==='option')base=base.inner!;
    if(!['scalar','nominal'].includes(base.kind))err(attrs.ref,'UseValue requires a logical scalar reference; got '+show(t));
    if(attrs.format)n.checkedTimeFormat=timeFormat(attrs.format,t,env).checked;
   }
  }
  for(const a of signature[n.name])if(builtinComponents[n.name].attributes[a].required&&!attrs[a])err(n,'Missing attribute '+a+' on '+n.name);
  const lookup=(a:string)=>{const v=attrs[a];if(v?.k!=='ref'||v.path.length!==1)err(v??n,a+' requires a declaration reference');const b=p.bindings.get(v.path[0]);if(!b&&failed.has(v.path[0]))throw new UpstreamTypeUnavailable();if(!b)err(v,'Unknown declaration '+v.path[0]);attributeType(a,b!.type);return b!;};
  if(['Table','ColumnChart'].includes(n.name)){const bound=presentationBound('data',lookup('data'));if(bound)throw bound;}
  if(['Table','ColumnChart'].includes(n.name)){const b=lookup('data');if((b.type.kind!=='table'&&b.type.kind!=='viewport')||b.type.inner!.kind!=='schema')err(attrs.data,'Expected Schema rows');if(n.name==='ColumnChart'&&b.viewport)n.checkedViewport={limit:Math.min(b.viewport.max_limit,100),offset:0};for(const a of n.name==='ColumnChart'?['x','value']:[]){if(attrs[a].k!=='projection')err(attrs[a],'Use $.field to select a row field');const t=checkedProjection(attrs[a],b.type.inner!);let numeric=present(t);while(numeric.kind==='nominal')numeric=numeric.inner!;if(a==='value'&&!['Int','Float'].includes(numeric.name??''))err(attrs[a],'Chart value must be numeric or a newtype with numeric representation');}}
  if(n.name==='Table'){
   const data=lookup('data'),rowFields=data.type.inner!.fields!,fields={...rowFields},spec=attrs.spec?figureSpec(attrs.spec,fields,n,env):{};
   const viewport=extractViewportSlice(spec,data,attrs.spec??n);
   for(const key of Object.keys(spec))if(!['columns','labels','title','precision','formats','value_labels'].includes(key))err(n,'Unknown Table option '+key);
   const columns=spec.columns??Object.keys(fields);
   if(!Array.isArray(columns)||columns.some((key:unknown)=>typeof key!=='string'||!Object.hasOwn(fields,key as string)))err(n,'Table columns must reference existing fields');
   if(spec.labels!==undefined&&(!spec.labels||typeof spec.labels!=='object'||Array.isArray(spec.labels)||Object.entries(spec.labels).some(([key,label])=>!Object.hasOwn(fields,key)||typeof label!=='string')))err(n,'Table labels require existing field names and text labels');
   if(spec.title!==undefined&&typeof spec.title!=='string')err(n,'Table title requires static text');
   if(spec.precision!==undefined)try{precision(spec.precision);}catch(e){err(n,(e as Error).message);}
   n.checkedPaths=Object.keys(fields).filter(key=>!Object.hasOwn(rowFields,key)).map(key=>key.split('.'));
   n.checkedSpec=spec;n.checkedFields=fields;
   if(viewport)n.checkedViewport=viewport;
   checkTableTotal(n,attrs.data);
  }
  if(n.name==='UseReport'&&lookup('ref').type.kind!=='report')err(n,'UseReport requires report');
  if(['UseValue','Table','ColumnChart','UseReport','br','hr'].includes(n.name)&&n.children.length)err(n,'Leaf component cannot have children');
  let invalidChild=false;
  function checkChild(c:Node,scope:Record<string,Type>){try{checkChildValue(c,scope);}catch(error){finding(error);invalidChild=true;}}
  function checkChildValue(c:Node,scope:Record<string,Type>){
   if(c.k==='literal')return;
   if(c.k==='iflet'){const t=infer(c.test,scope);if(t.kind!=='option')err(c.test,'if let Some requires Option(T)');const nested={...scope,[c.name]:t.inner!};c.yes.forEach((child:Node)=>checkChild(child,nested));c.no.forEach((child:Node)=>checkChild(child,scope));return;}
   if(c.k==='if'){bool(c.test,infer(c.test,scope));[...c.yes,...c.no].forEach((child:Node)=>checkChild(child,scope));return;}
   if(['Report','Answer'].includes(c.name))err(c,'Declare report separately and reference it with UseReport; Answer is the unique root');
   const t=tree(c,scope,activeContainer);if(!['content','figure'].includes(t.kind))err(c,'Expected inline content or a chart component');
  }
  n.children.forEach((c:Node)=>checkChild(c,env));if(invalidChild)throw new UpstreamTypeUnavailable();
  return{kind:n.name==='Answer'?'answer':n.name==='Report'?'report':n.name==='ColumnChart'?'figure':'content'};
 }
 const syntaxFindings:Fault[]=[];
 let parsedDeclarations:Node[];
 try{parsedDeclarations=parse(source,syntaxFindings);}catch(error){
  if(error instanceof Fault){
   diagnostics.report(faultDiagnostic(error,'syntax'));
   if(!partial)throw new DiagnosticFailure(source,diagnostics.list(),p.warnings);
   return p;
  }
  throw error;
 }
 const declarations=composeRemotePlans(parsedDeclarations,(asset,d)=>d.severity==='error'?diagnostics.report({...d,asset}):p.warnings.push({...d,asset,severity:'warning'}));
 for(const e of syntaxFindings)diagnostics.report(faultDiagnostic(e,'syntax'));
 let localId=0;
 for(let declarationIndex=0;declarationIndex<declarations.length;declarationIndex++){
  const d=declarations[declarationIndex];
  asset=d.owner?d.owner+(d.label?' / '+d.label:''):d.name;
  if(d.k==='declaration'&&d.value.k==='query'&&!d.value.loweredBindings){
   try{if(!model)err(d.value,'Remote query proof requires a model integration',{code:'model-unavailable',reason:'远端结果类型尚未由模型证明；独立本地节点仍会继续检查',suggestion:'配置实现 ModelCheckPort 的集成模块后完成远端证明'});d.value=lowerNodeBindings(d.value,model,finding,warn);}catch(error){finding(error);failed.add(d.name);continue;}
  }
  if(d.k==='declaration'&&hasPlanBindings(d.value)){
   try{const expanded=lowerPlanBindings(d,()=>`@block/${localId++}`,new Set(p.bindings.keys()),model!,finding,settle,expandSelectedGroup,warn);declarations.splice(declarationIndex,1,...expanded);declarationIndex--;}
   catch(error){finding(error);failed.add(d.name);}
   continue;
  }
  if(d.k==='invalid'){failed.add(d.name);continue;}
  try{
  if(p.types.has(d.name)||p.bindings.has(d.name))err(d,'Duplicate declaration '+d.name);
  if(d.k==='type'){const t=type(d.value);if(t.kind==='nominal'&&d.value.name==='struct')t.name=d.name;p.types.set(d.name,t);continue;}
  let t:Type,kind='value',modelShape:CheckedIntent|undefined,modelOrdering:Ordering[]=[];const parameters:Node[]=[];
  if(d.value.k==='context'){
   if(d.declarationKind!=='data')err(d,'context! must directly initialize a top-level data declaration');
   if(p.contextType?.kind!=='schema')err(d,'context! requires a host-provided Schema contract');
   const fields:Record<string,Type>=Object.create(null);
   for(const field of d.value.fields){
    if(Object.hasOwn(fields,field.name))err(field,'Duplicate context field '+field.name);
    const selector=field.value;
    if(selector.k!=='ref'||selector.path.length!==1||!Object.hasOwn(contextSelectors,selector.path[0]))err(selector,'Context selection requires '+Object.keys(contextSelectors).join(' or '));
    const selected=contextSelectors[selector.path[0]],key=selected.key;
    if(!p.contextType!.fields![key])err(selector,'Host does not provide '+selector.path[0]);
    field.contextKey=key;field.resolvedType=selected.type;fields[field.name]=field.resolvedType;
   }
   t=d.value.resolvedType={kind:'schema',fields};
  }
  else if(d.value.k==='call'&&d.value.name==='input'){
   if(d.value.args.length!==0)err(d.value,'input() accepts no arguments; declare the input type with data request: Params = input();');
   if(!d.annotation)err(d,'input() requires an explicit Schema type annotation');
   t=type(d.annotation);if(t.kind!=='schema')err(d,'input() annotation must be Schema');
  }
  else if(d.value.k==='call'&&d.value.name==='table'){
   if(d.value.args.length!==1||d.value.args[0].k!=='array')err(d,'table requires a finite array of Schema rows');
   const rows=d.value.args[0].items;let element:Type;
   if(d.annotation){const annotated=type(d.annotation);if(annotated.kind!=='table'||annotated.inner?.kind!=='schema')err(d,'table annotation must be Table(Schema)');element=annotated.inner!;}
   else {if(!rows.length)err(d,'Empty table requires an explicit Table(Schema) annotation');element=infer(rows[0]);if(element.kind!=='schema')err(d,'table elements must be Schema rows');}
   for(const row of rows)assign(row,element);
   for(const field of Object.values(element.fields!))if(!['scalar','nominal'].includes(present(field).kind))err(d,'table fields must be logical scalars');
   t={kind:'table',inner:element};kind='literal_table';
  }
  else if(d.value.k==='query'){
   if(!model)err(d,'query requires a model type/transform adapter');
   const lastStep=d.value.steps.at(-1);
   const conversion=['into_opt','into_one','into_scalar'].includes(lastStep?.name)?lastStep:undefined;
   if(conversion&&conversion.name!=='into_scalar'&&conversion.args.length)err(conversion,conversion.name+' accepts no arguments');
   const steps=conversion?d.value.steps.slice(0,-1):d.value.steps;
   const query={...d.value,steps};
   const intent=modelQuery(query,parameters);
   const encoded=encodeIntent(intent,sourceEvidence,model?.supportsLiteralFalse);
   const expectedProof=proofTarget(intent,model!.contractId,encoded);
   let shape!:CheckedIntent;try{shape=model!.check_type(intent,encoded);}catch(error){throw modelFailure(error,intent,d.value);}
   try{verifyReceipt(shape.receipt,expectedProof);}catch(e){err(d,(e as Error).message);}
   const scan=intent.source.kind==='scan'?intent.source:undefined;
   const projection=intent.steps.find(s=>s.kind==='project');
   const cast=intent.steps.findLast(step=>step.kind==='cast_as');
   if(!cast&&scan&&(projection?.kind!=='project'||projection.value.kind!=='record'))return err(d,'Model query requires a named record projection');
   const expectedFields=projection?.kind==='project'&&projection.value.kind==='record'?Object.entries(projection.value.fields):[];
   const partition=intent.steps.find(step=>step.kind==='top_per'&&step.countRows);
   if(partition?.kind==='top_per'){
    // The model proves complete partition coverage before applying the final limit.
    for(const name of ['partition_total_count','partition_fetched_count']){
     if((scan&&expectedFields.some(([field])=>field===name))||!same(shape.element.fields?.[name]??scalar('Unknown'),scalar('Int')))err(d,'Invalid truncate_per count column '+name);
    }
   }
   const actualFields=Object.entries(shape.element.fields??{});
   const presence=modelPresence(scan?.root??0,scan?.pair,intent.steps,scan?.nodes.length??0);
   const distinctCount=intent.steps.at(-1)?.kind==='count_distinct';
   const scalarCount=distinctCount||conversion?.name==='into_scalar';
   if(scalarCount&&(shape.container!=='table'||shape.minRows!==1||shape.maxRows!==1||actualFields.length!==1||actualFields[0][0]!=='count'||!same(actualFields[0][1],scalar('Int'))))err(d,'Model result must be a single exact count column');
   if(!cast&&!scalarCount&&scan){
    if(shape.element.kind!=='schema')err(d,'Model result Schema does not match the authored projection: expected schema, got '+show(shape.element));
    const schemaIssues:string[]=[],actualMap=new Map(actualFields),expectedNames=new Set(expectedFields.map(([name])=>name));
    expectedFields.forEach(([name,value],i)=>{
     const actualType=actualMap.get(name);
     if(!actualType){schemaIssues.push('missing column '+name);return;}
     if(actualFields[i]?.[0]!==name)schemaIssues.push('column '+name+' shifted position (expected index '+i+', got '+actualFields[i]?.[0]+')');
     if(scan.pair&&value.kind==='call'&&['sum','avg','min','max'].includes(value.name))return;
     const nonnull=value.kind==='call'&&value.name==='deny_none',member=nonnull&&value.kind==='call'?value.args[0]:value;
     if(member.kind!=='member'&&member.kind!=='utc_bucket'&&member.kind!=='calendar_bucket'&&member.kind!=='to_datetime_utc'){
      schemaIssues.push('unsupported projection expression for '+name);return;
     }
     const base=member.kind==='utc_bucket'||member.kind==='calendar_bucket'||member.kind==='to_datetime_utc'?(member.member.type.kind==='option'?optional(scalar('Instant')):scalar('Instant')):member.member.type;
     const expected=nonnull?present(base):member.member.kind==='dimension'&&presence.get(member.node)?optional(base):base;
     if(!same(actualType,expected))schemaIssues.push(name+': expected '+show(expected)+', got '+show(actualType));
    });
    for(const [name,type] of actualFields){
     if(expectedNames.has(name)||(partition&&['partition_total_count','partition_fetched_count'].includes(name)))continue;
     schemaIssues.push('unexpected column '+name+' ('+show(type)+')');
    }
    if(schemaIssues.length)err(d,'Model result Schema does not match the authored projection: '+schemaIssues.join('; '),{
     reason:'模型返回的 Schema 列名、业务类型或可空性与查询投影声明不一致：'+schemaIssues.join('；'),
     suggestion:'核对报错列名及其预期类型/可空性（例如连接后是否需要 allow_none 或 deny_none，或类型是否已换算）'
    });
   }
   for(const b of d.value.editorBindings??[]){
    const node=scan?.nodes[d.value.bindings.findIndex((v:Node)=>v.name===b.path[0])];
    const type=b.path[0]==='out'?shape.element:node?{kind:'schema',fields:Object.fromEntries(Object.entries(node.dataset.members).map(([key,m])=>[key,m.type]))} as Type:undefined;
    if(type)p.references.push({at:b.at,path:b.displayPath,type,rootType:type});
   }
   visitEditorRefs(d.value.steps,ref=>{
    if(ref.path[0]!=='out'||!ref.displayPath)return;
    const type=ref.path.length===1?shape.element:shape.element.fields?.[ref.path[1]];
    if(type)p.references.push({at:ref.at,path:ref.displayPath,type,rootType:shape.element});
   });
   const pivot=intent.steps.find(s=>s.kind==='pivot');
   const viewportStep=intent.steps.find(s=>s.kind==='viewport');
   if(pivot?.kind==='pivot'){
    const wanted=pivot.options,actual=shape.pivot;
    const expectedMaxRows=viewportStep?shape.viewport?.max_limit:wanted.max_rows;
    const fieldsMismatch=!actual
     ||actual.index!==wanted.index
     ||actual.columns!==wanted.columns
     ||actual.values!==wanted.values
     ||actual.max_columns!==wanted.max_columns
     ||(actual.rank_columns??undefined)!==wanted.rank_columns
     ||(!viewportStep&&actual.max_rows!==wanted.max_rows)
     ||shape.maxRows!==expectedMaxRows;
    if(fieldsMismatch)err(d,'Model result does not match the authored pivot contract');
    const axisOptions=d.value.steps.at(-1)?.args?.[0]?.fields as Node[]|undefined;
    settle(['index','columns'] as const,axis=>{
     const name=wanted[axis],actual=shape.element.fields?.[name];
     const location=axisOptions?.find(field=>field.name===axis)?.value??d;
     if(!actual)return err(location,'pivot '+axis+' references missing projected column '+name);
     if(actual.kind==='option')err(location,'pivot '+axis+' column '+name+' requires a nonnullable type; got '+show(actual));
    });
    if(wanted.rank_columns==='FirstLastDeclineDescKeyAsc'&&!numeric(shape.element.fields![wanted.values])){
     err(d.value.steps.at(-1)!,'Pivot first_last_decline requires a numeric metric');
    }
    if(wanted.rank_columns==='SumDescKeyAsc'){
     const metric=shape.element.fields![wanted.values];
     if(!numeric(metric)||present(metric).codec?.operations&&!present(metric).codec!.operations!.includes('Sum')){
      err(d.value.steps.at(-1)!,'Pivot rank_columns requires an additive numeric metric');
     }
    }
    // Both axes are capped by the pivot executor before packing. A possible
    // key domain larger than the budget does not imply overflow in this window.
   }else if(shape.pivot)err(d,'Model returned an unexpected pivot contract');
   const take=intent.steps.find(s=>s.kind==='take');
   if(viewportStep){
    if(conversion)err(conversion,'Cannot apply '+conversion.name+' after fit_to_view()');
    if(shape.container!=='viewport'||!shape.viewport||!shape.hasTotal||!Number.isSafeInteger(shape.viewport.default_limit)||!Number.isSafeInteger(shape.viewport.max_limit)||shape.viewport.default_limit<1||shape.viewport.default_limit>shape.viewport.max_limit||shape.viewport.max_limit>MAX_RESULT_ROWS)err(modelLocations.get(viewportStep)??d,'Model returned an invalid viewport contract');
   }else if(shape.container!=='table')err(d,'Model result container does not match the authored query');
   if(conversion?.name==='into_opt'){
    if(shape.pivot)err(conversion,'into_opt requires Table(Schema)');
    requireOptionalRowBound(conversion,shape.maxRows);
   }else if(conversion?.name==='into_one'){
    if(shape.pivot)err(conversion,'into_one requires Table(Schema)');
    requireSingleRowBound(conversion,shape.minRows,shape.maxRows);
   }else if(conversion?.name==='into_scalar'){
    if(shape.pivot)err(conversion,'count requires Table(Schema)');
   }
   if(take&&(shape.maxRows===undefined||shape.maxRows>take.count))err(d,'Model result bound exceeds the authored limit('+take.count+')');
   if(shape.element.kind!=='schema'||shape.maxRows!==undefined&&(!Number.isInteger(shape.maxRows)||shape.maxRows<0))err(d,'Model query must publish a record Schema and valid result bound');
   for(const t of Object.values(shape.element.fields!)){const base=present(t);if(!['scalar','nominal'].includes(base.kind))err(d,'Model columns must be logical scalars');}
   if(shape.maxRows===undefined||shape.maxRows>MAX_RESULT_ROWS){
    const msg=shape.maxRows===undefined
     ?'Remote execution requires a proven result bound (unbounded)'
     :'Remote execution requires a proven result bound <= '+MAX_RESULT_ROWS;
    const status=shape.maxRows===undefined?'尚未落入有限视界':'静态上界为 '+shape.maxRows+' 行，超出单次表达范围';
    err(d,msg,{
     code:'query-bound',
     reason:(d.owner??d.name)+' '+status+'。本地下游不能限制远端取数',
     suggestion:'在远端阶段结束前把结果收口到有限视界：展示有序清单或图表滑窗用 order_by(...) |> fit_to_view()；业务排名用 order_by(...) |> top(n)（n <= '+MAX_TOP_ROWS+'）；统计汇总用 group_by(...) / count()；多线趋势用 pivot（线数 <= '+MAX_PIVOT_COLUMNS+'、点数 <= '+MAX_RESULT_ROWS+'）'
    });
   }
   if(intent.steps.some(s=>s.kind==='order_by')){let key='_dari_remote_order';while(Object.hasOwn(shape.element.fields!,key))key+='_';modelOrdering=[{key,direction:'asc'}];}
   const axes=shape.pivot;
   const fields=shape.element.fields!;
   t=axes?{kind:'pivot',inner:shape.element,fields:{index:fields[axes.index],key:fields[axes.columns],value:fields[axes.values]}}
    :scalarCount?scalar('Int')
    :conversion?.name==='into_one'?shape.element
    :{kind:conversion?.name==='into_opt'?'option':shape.container,inner:shape.element};
   kind='model';modelShape=shape;
  }
  else if(d.value.k==='tree'){t=tree(d.value.root);kind='tree';}
  else t=infer(d.value);
  if(!d.internal){
   const role=d.declarationKind;
   if(role==='data'&&['answer','figure','report','content'].includes(t!.kind))err(d,'data requires a data value; put charts inline in report or answer');
   if(['report','answer'].includes(role)&&(d.value.k!=='tree'||t!.kind!==role))err(d,role+' requires tree! with a '+(role==='answer'?'Answer':role==='report'?'Report':'chart or Table')+' root');
  }
  if(d.annotation){
   const wanted=type(d.annotation);
   if(!compatible(wanted,t!))err(d,'Declaration annotation expects '+show(wanted)+'; got '+show(t!),mismatchDetails(wanted,t!));
   if(wanted.kind==='option'&&t!.name==='None')t=wanted;
  }if(d.editorBinding){const b=d.editorBinding;p.references.push({at:b.nameAt??b.at,path:[b.displayName??b.name],type:t!,rootType:t!});}const hasBoundaryTie=(kind==='model'&&(!!modelShape?.boundaryTie||d.value.steps.some((step:Node)=>step.name==='top')))||(d.value.k==='ref'&&d.value.path.length===1&&!!p.bindings.get(d.value.path[0])?.hasBoundaryTie);p.bindings.set(d.name,{internal:!!d.internal,type:t!,ast:d.value,kind,modelPlan:modelShape?.plan,pivot:modelShape?.pivot,viewport:modelShape?.viewport,includeTotal:kind==='model'&&!!modelShape?.viewport,hasBoundaryTie,parameters,result:(modelShape?{element:modelShape.element,container:t!.kind==='option'?'option':t!.kind==='viewport'?'viewport':'table',minRows:modelShape.minRows,maxRows:modelShape.maxRows,keyColumns:modelShape.keyColumns,ordering:modelOrdering}:kind==='literal_table'?{element:t!.inner!,container:'table',minRows:d.value.args[0].items.length,maxRows:d.value.args[0].items.length,ordering:[]}:undefined)});
  }catch(error){finding(error);if(!p.bindings.has(d.name)&&!p.types.has(d.name))failed.add(d.name);}
 }
 if(diagnostics.hasErrors()&&!partial)throw new DiagnosticFailure(source,diagnostics.list(),p.warnings);
 if(p.bindings.get(p.answer)?.type.kind!=='answer'&&!diagnostics.hasErrors())diagnostics.report(faultDiagnostic(new Fault('One answer tree! { Answer [...] }; is required',source.length),'type'));
 if(diagnostics.hasErrors()&&!partial)throw new DiagnosticFailure(source,diagnostics.list(),p.warnings);return p;
}
