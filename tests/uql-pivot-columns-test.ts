import assert from 'node:assert/strict';
import {mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {DatabaseSync} from 'node:sqlite';
import {check} from '@local/dari-core';
import {createIntegration} from './legacy-model.ts';
import {openUqlReferenceExecutor} from './uql-reference-executor.ts';

const model=process.argv[2]??new URL('../../lab-ontology/dist/ontology_ic.wasm',import.meta.url).pathname;
const dir=mkdtempSync(join(tmpdir(),'dari-uql-pivot-'));
const database=join(dir,'test.sqlite');
const db=new DatabaseSync(database);
db.exec('CREATE TABLE NetworkDeviceKPI (cpuUsage REAL, resId TEXT, ts TEXT)');
const insert=db.prepare('INSERT INTO NetworkDeviceKPI VALUES (?, ?, ?)');
for(const day of [1,2,3]){
 const timestamp='2026-12-0'+day+'T00:00:00.000Z';
 insert.run(10,'a',timestamp);
 insert.run(20,'b',timestamp);
 insert.run(30,'c',timestamp);
}
db.close();

const reference=openUqlReferenceExecutor(database);
const pages:string[][]=[];
try{
 const integration=await createIntegration({model,dialect:'Uql',uql:{
  async read(page){
   assert.equal(Reflect.get(page,'pivot'),undefined);
   const result=await reference.read(page);
   assert.ok(page.columns?.length);
   const names=page.columns.map(column=>column.name);
   assert.deepEqual([...names].sort(),Object.keys(result.rows[0]).sort());
   if(names.includes('pivot_index')){
    assert.deepEqual(names,Object.keys(result.rows[0]));
    assert.equal(page.columns[0].type,'DateTimeUtc');
    assert.equal(page.columns[0].wire_encoding,'epoch_millis');
    assert.equal(page.columns[0].nullable,true);
    assert.equal(page.columns.find(column=>column.name==='k0')?.nullable,true);
    assert.equal(page.columns.find(column=>column.name==='v0')?.nullable,true);
   }
   pages.push(names);
   return result;
  },
  async close(){},
 }});
 try{
  const plan=(ranked:boolean)=>check(`
   data trend = query! {
    from(ic::NETWORK_DEVICE_KPI as k)
    ${ranked?'':'|> filter(k.res_id == ic::NetworkDeviceById("a"))'}
    |> group_by({ts:k.ts, dev:k.res_id})
    |> project({ts:$.ts, dev:$.dev, cpu:avg(k.cpu_usage)})
    |> pivot({index:$.ts, columns:$.dev, values:$.cpu, max_columns:2${ranked?', rank_columns:[desc(window_measure($.cpu)), asc($.dev)]':''}})
    |> fit_to_view()
   };
   answer tree! { Answer [LineChart(data = trend)] };
  `,integration.checker,integration.options).bindings.get('trend')!.modelPlan;
  const detail={offset:0,limit:3};
  const ordinary=await integration.executor.execute(plan(false),[],false,detail);
  assert.equal(ordinary.pivot?.length,3);
  assert.equal(ordinary.candidateCount,undefined);
  const ranked=plan(true);
  const selected=await integration.executor.execute(ranked,[],false,detail);
  assert.equal(selected.candidateCount,3);
  const overview=await integration.executor.execute(ranked,[],false,{...detail,mode:'overview',buckets:2});
  assert.equal(overview.candidateCount,3);
  assert.equal(overview.overview?.length,2);
  const counts=['row_count','column_count','null_axes','duplicate_coordinates'];
  assert.deepEqual(pages[0],['pivot_index','k0','v0','k1','v1',...counts]);
  assert.deepEqual(pages[1],[...pages[0],'candidate_count']);
  assert.ok(pages[2].includes('bucket')&&pages[2].includes('candidate_count'));
 }finally{await integration.close();}
}finally{
 await reference.close();
 rmSync(dir,{recursive:true,force:true});
}
console.log('UQL pivot wire columns match detail and overview SQL');
