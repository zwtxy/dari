import {DiagnosticFailure} from '@local/dari-core';
import {frontendProgram} from './frontend.ts';
import {readFileSync} from 'node:fs';
import {packProgram,loadProgram,type CompiledProgram} from './program.ts';
import type {SourceHints,ModelCheckPort,ModelExecutionPort,Type,BoundaryTieResult,SqlRow,OverviewBucket,OverviewStat} from '@local/dari-core';
import {openPostgres,type PostgresExecutor} from './postgres-executor.ts';
import {openSqlite,type SqliteExecutor} from './sqlite-executor.ts';
import {openModel,createBinder,modelImplementationId} from './telora-model.ts';
import {resolveDialect,type ModelDialect} from './dialect.ts';
import type {UqlExecutor,UqlQuery,UqlResultColumn} from './uql-executor.ts';
import {dariHost} from './dari-host.ts';
import {infoContracts} from './dari-info-contract.ts';
/** Trusted integration loaded by the independent DARI service/LSP, never by draft source. */
type Options={model?:string;database?:string;postgres?:string;postgresEnv?:string;checkOnly?:boolean;dialect?:ModelDialect;uql?:UqlExecutor;sqlite?:SqliteExecutor;postgresExecutor?:PostgresExecutor};
export async function createIntegration(options:Options){
 if(!options.model)throw Error('DARI ontology integration requires model');
 const config=configuration(options);
 return integrateModel(options,config,await openModel(options.model,config.dialect));
}

export function integrateModel(options:Options,{dialect,connectionString}:ReturnType<typeof configuration>,bridge:Awaited<ReturnType<typeof openModel>>){
 const checker:ModelCheckPort=bridge.model;
 const execution=executionPorts(options,dialect,connectionString,checker);
 const scalar=(name:string):Type=>({kind:'scalar',name});
 const settings={host:dariHost,contextContractId:'dari-context/v2',contextType:{kind:'schema',fields:{now:scalar('Instant'),epochMillis:scalar('Instant'),timeZone:{kind:'option',inner:scalar('String')}}}};
 function checkProgram(source:string){
  if(typeof source!=='string'||Buffer.byteLength(source)>262144)throw Error('Expected source up to 256 KiB');
  return frontendProgram(source,bridge,settings);
 }
 return {...execution,checker,checkProgram,modelAbiTimeout:()=>bridge.stats.timeout?.modelAbiOperation,
  analyzeProgram(source:string){
   if(typeof source!=='string'||Buffer.byteLength(source)>262144)throw Error('Expected source up to 256 KiB');
   const partialTypes=new Map<string,Type>(),sourceHints:SourceHints=new Map();
   try{return {program:frontendProgram(source,bridge,settings,partialTypes,sourceHints),sourceHints,diagnostics:[]};}
   catch(error){if(error instanceof DiagnosticFailure)return {diagnostics:error.diagnostics,partialTypes,sourceHints};throw error;}
  },
  compile(source:string){
   return packProgram(checkProgram(source),dialect,bridge.contract.codec_descriptors,bridge.codecs);
  },
  bridge:{stats:bridge.stats},options:settings,inspect:(points:unknown)=>{
  if(!Array.isArray(points))throw Error('inspect expects a list of knowledge points');return infoContracts(bridge.model,points);
 },close:async()=>{await Promise.all([execution.close(),bridge.close()]);}};
}

export function configuration(options:Options){
 const connectionString=options.postgres??(options.postgresEnv?process.env[options.postgresEnv]:undefined);
 if(options.postgresEnv&&!connectionString&&!options.postgresExecutor)throw Error('Missing PostgreSQL connection environment variable '+options.postgresEnv);
 if(options.database && connectionString)throw Error('Configure one remote database');
 const dialect=resolveDialect({dialect:options.dialect,postgres:!!connectionString || !!options.postgresExecutor || (!!options.checkOnly && options.dialect==='Postgres')});
 if(dialect==='Uql'&&!options.uql&&!options.checkOnly)throw Error('UQL dialect requires a UQL executor');
 return {dialect,connectionString};
}

// Only internal worker messages supply compiled programs. Never interpret a
// client-provided service request as a plan or as a codec registration.
export function createExecution(options:Options,artifact:CompiledProgram,source:string,implementationId?:string){
 const {dialect,connectionString}=configuration(options);
 if(!implementationId&&!options.model)throw Error('Execution requires a model identity');
 implementationId??=modelImplementationId(readFileSync(options.model!),dialect);
 const program=loadProgram(artifact,source,dialect,implementationId,dariHost,'dari-context/v2');
 const identity={contractId:program.modelContractId!,implementationId};
 return {...executionPorts(options,dialect,connectionString,identity),program};
}

function executionPorts(options:Options,dialect:ModelDialect,connectionString:string|undefined,checker:Pick<ModelCheckPort,'contractId'|'implementationId'>){
 const prepare=createBinder(dialect);
 const uql=dialect==='Uql'?options.uql:undefined;
 const ownedPostgres=!options.postgresExecutor&&connectionString&&!options.checkOnly?openPostgres(connectionString):undefined;
 const postgres=options.postgresExecutor??ownedPostgres;
 let ownedSqlite:SqliteExecutor|undefined;
 const getSqlite=()=>{
  if(options.sqlite)return options.sqlite;
  if(!options.database)throw Error('Remote IC execution requires a database path');
  return ownedSqlite??=openSqlite(options.database);
 };
 type PreparedQuery=ReturnType<typeof prepare>;
 function uqlColumn(query:PreparedQuery,name:string):UqlResultColumn {
  const result=query.columns.find(c=>c.name===name);
  if(!result)throw Error('UQL page references an unchecked column: '+name);
  return result;
 }
 const integer=(name:string,nullable=false):UqlResultColumn=>({name,type:'Int',nullable});
 function uqlPivotPage(query:PreparedQuery,pivot:NonNullable<PreparedQuery['pivot']>):UqlQuery {
  const axis=uqlColumn(query,pivot.index);
  const key=uqlColumn(query,pivot.columns);
  const value=uqlColumn(query,pivot.values);
  const columns:UqlResultColumn[]=[{...axis,name:'pivot_index',nullable:true}];
  for(let slot=0;slot<pivot.max_columns;slot++){
   columns.push({...key,name:'k'+slot,nullable:true},{...value,name:'v'+slot,nullable:true});
  }
  columns.push(...['row_count','column_count','null_axes','duplicate_coordinates'].map(name=>integer(name)));
  if(query.isViewportPivot&&pivot.rank_columns)columns.push(integer('candidate_count'));
  return {sql:query.sql,bindings:query.bindings,columns,max_rows:query.max_rows};
 }
 function uqlOverviewPage(query:PreparedQuery):UqlQuery{
  const column=(name:string)=>uqlColumn(query,name);
  const metrics=(value:UqlResultColumn,min:string,avg:string,max:string,count:string,nullableCount=false):UqlResultColumn[]=>[
   {...value,name:min,nullable:true}, {name:avg,type:'Float',nullable:true}, {...value,name:max,nullable:true}, {...integer(count),nullable:nullableCount},
  ];
  const packedNullable=Boolean(query.overviewPivotPacked);
  const columns=['bucket','bucket_count','first_pos','last_pos'].map(name=>integer(name,packedNullable));
  let maxRows=query.overviewBuckets;
  if(query.pivot){
   const {index,columns:series,values,max_columns}=query.pivot;
   const axis=column(index),key=column(series),value=column(values);
   columns.push({...axis,name:'first_index',nullable:packedNullable||axis.nullable},{...axis,name:'last_index',nullable:packedNullable||axis.nullable});
   if(query.overviewPivotPacked){
    columns.push(integer('series_count',true),integer('column_count'),integer('null_axes'),integer('duplicate_coordinates'));
    if(query.pivot.rank_columns)columns.push(integer('candidate_count'));
    for(let slot=0;slot<max_columns;slot++){
     columns.push({...key,name:'k'+slot,nullable:true},...metrics(value,'min'+slot,'avg'+slot,'max'+slot,'cnt'+slot,true));
    }
   }else{
    maxRows*=max_columns;
    columns.push({...key,name:'pivot_key'},...metrics(value,'min_v','avg_v','max_v','cnt_v'));
   }
  }else{
   for(const name of query.overviewAxisCols){
    const axis=column(name);
    columns.push({...axis,name:'first__'+name},{...axis,name:'last__'+name});
   }
   for(const name of query.overviewNumericCols){
    columns.push(...metrics(column(name),'min__'+name,'avg__'+name,'max__'+name,'cnt__'+name));
   }
  }
  return {sql:query.sql,bindings:query.bindings,columns,max_rows:maxRows};
 }
 function toNullableNum(v:unknown):number|null{
  if(v===null||v===undefined||v==='')return null;
  const n=Number(v);
  return Number.isFinite(n)?n:null;
 }
 function requireAxisCount(row:SqlRow,name:string):number{
  const raw=row[name];
  if(raw===undefined||raw===null||raw===''||typeof raw==='boolean')throw Error('Pivot overview is missing required axes validation metadata: '+name);
  const n=Number(raw);
  if(!Number.isSafeInteger(n)||n<0)throw Error('Pivot overview has invalid axes validation metadata: '+name);
  return n;
 }
 function decodeOverviewRows(rawRows:SqlRow[],query:PreparedQuery):OverviewBucket[]{
  if(query.isPivotOverview){
   const byBucket=new Map<number,OverviewBucket>();
   const maxColumns=query.pivot!.max_columns;
   if(query.overviewPivotPacked){
    if(rawRows.length===0)throw Error('Pivot overview is missing required axes validation metadata');
    const first=rawRows[0];
    const nullAxes=requireAxisCount(first,'null_axes');
    const dupCoords=requireAxisCount(first,'duplicate_coordinates');
    const colCount=requireAxisCount(first,'column_count');
    if(nullAxes>0)throw Error('Pivot overview contains null axis values');
    if(dupCoords>0)throw Error('Pivot overview contains duplicate coordinates');
    if(colCount>maxColumns)throw Error('Pivot overview columns exceed max_columns ('+maxColumns+')');
   }
   for(const row of rawRows){
    if(query.overviewPivotPacked&&(row.bucket===null||row.bucket===undefined))continue;
    const bucket=Number(row.bucket);
    let entry=byBucket.get(bucket);
    if(!entry){
     entry={
      bucket,
      count:Number(row.bucket_count??0),
      first_pos:Number(row.first_pos??0),
      last_pos:Number(row.last_pos??0),
      first_index:row.first_index,
      last_index:row.last_index,
      series:{},
     };
     byBucket.set(bucket,entry);
    }
    const addSeries=(key:unknown,min:unknown,avg:unknown,max:unknown,count:unknown)=>{
     if(key===null||key===undefined)return;
     const stat:OverviewStat={min:toNullableNum(min),avg:toNullableNum(avg),max:toNullableNum(max),count:Number(count??0)};
     Object.defineProperty(entry.series!,String(key),{value:stat,enumerable:true,configurable:true,writable:true});
    };
    if(query.overviewPivotPacked){
     const seriesCount=Number(row.series_count);
     if(!Number.isSafeInteger(seriesCount)||seriesCount<1||seriesCount>maxColumns)throw Error('Pivot overview columns exceed max_columns ('+maxColumns+')');
     for(let slot=0;slot<seriesCount;slot++){
      addSeries(row['k'+slot],row['min'+slot],row['avg'+slot],row['max'+slot],row['cnt'+slot]);
     }
    }else{
     addSeries(row.pivot_key,row.min_v,row.avg_v,row.max_v,row.cnt_v);
    }
   }
   return [...byBucket.values()].sort((a,b)=>a.bucket-b.bucket);
  }
  return rawRows.map(row=>{
   const axis:Record<string,{first:unknown;last:unknown}>={};
   for(const col of query.overviewAxisCols){
    axis[col]={first:row['first__'+col],last:row['last__'+col]};
   }
   const metrics:Record<string,OverviewStat>={};
   for(const col of query.overviewNumericCols){
    metrics[col]={
     min:toNullableNum(row['min__'+col]),
     avg:toNullableNum(row['avg__'+col]),
     max:toNullableNum(row['max__'+col]),
     count:Number(row['cnt__'+col]??0),
    };
   }
   return {
    bucket:Number(row.bucket),
    count:Number(row.bucket_count??0),
    first_pos:Number(row.first_pos??0),
    last_pos:Number(row.last_pos??0),
    axis,
    metrics,
   };
  });
 }
 function finalizeBoundaryTie(rawRows:SqlRow[],columns:{name:string}[],spec?:{limit:number;keys:string[];display_keys:string[]}):{rows:SqlRow[];boundaryTie?:BoundaryTieResult}{
  if(!spec)return {rows:rawRows,boundaryTie:undefined};
  const hasExtra=rawRows.length>spec.limit;
  const tied=hasExtra&&spec.keys.every(key=>{
   const a=rawRows[spec.limit-1][key],b=rawRows[spec.limit][key];
   return (a==null&&b==null)||a===b;
  });
  const allowed=new Set(columns.map(c=>c.name));
  const rows=rawRows.slice(0,spec.limit).map(row=>{
   const keys=Object.keys(row);
   if(keys.every(k=>allowed.has(k)))return row;
   const cleaned:SqlRow={};
   for(const k of keys)if(allowed.has(k))cleaned[k]=row[k];
   return cleaned;
  });
  return {rows,boundaryTie:{tied,rank:spec.limit,keys:spec.display_keys}};
 }
 function candidateCount(rows:SqlRow[]){
  const count=rows[0]?.candidate_count;
  if(count===undefined)return {};
  const candidateCount=Number(count);
  if(!Number.isSafeInteger(candidateCount)||candidateCount<0)throw Error('Invalid pivot candidate count');
  return {candidateCount};
 }
 const executor:ModelExecutionPort={contractId:checker.contractId,implementationId:checker.implementationId,async execute(plan,parameters,includeTotal,viewport){
  const query=prepare(plan,parameters,false,undefined,viewport);
  if(query.isOverview){
   if(uql){
    const page=await uql.read(uqlOverviewPage(query),includeTotal?prepare(plan,parameters,true):undefined);
    return {rows:[],columns:query.columns,max_rows:query.max_rows,...candidateCount(page.rows),overview:decodeOverviewRows(page.rows,query),total:page.total};
   }
   if(postgres){
    const result=await postgres.read(query,includeTotal?prepare(plan,parameters,true):undefined);
    return {rows:[],columns:query.columns,max_rows:query.max_rows,...candidateCount(result.rows),overview:decodeOverviewRows(result.rows,query),total:result.total};
   }
   const result=await getSqlite().read(query,includeTotal?prepare(plan,parameters,true):undefined);
   return {rows:[],columns:query.columns,max_rows:query.max_rows,...candidateCount(result.rows),overview:decodeOverviewRows(result.rows,query),...(includeTotal?{total:result.total}:{})};
  }
  if(uql&&!query.pivot){
   const page=await uql.read(query,includeTotal?prepare(plan,parameters,true):undefined);
   const {rows,boundaryTie}=finalizeBoundaryTie(page.rows,query.columns,query.boundary_tie);
   return {rows,columns:query.columns,max_rows:query.max_rows,total:page.total,...(boundaryTie?{boundaryTie}:{})};
  }
  if(query.pivot){
   const {max_rows,max_columns}=query.pivot;
   const packed=uql?(await uql.read(uqlPivotPage(query,query.pivot))).rows:postgres?(await postgres.read(query)).rows:(await getSqlite().read(query)).rows;
   if(!packed.length)return {rows:[],columns:query.columns,max_rows:query.max_rows??max_rows,pivot:[],...(query.isViewportPivot?{total:0}:{})};
   const axes=packed[0];
   const rowCount=Number(axes.row_count);
   if(!query.isViewportPivot&&max_rows!==undefined&&rowCount>max_rows)throw Error('Pivot index exceeds max_rows ('+max_rows+')');
   if(Number(axes.column_count)>max_columns)throw Error('Pivot columns exceed max_columns ('+max_columns+')');
   if(Number(axes.null_axes)||Number(axes.duplicate_coordinates))throw Error('Pivot requires unique coordinates with nonnullable axes');
   const pivot=packed.filter(row=>row.pivot_index!=null).map(row=>{
    if(!uql)return {index:row.pivot_index,cells:JSON.parse(String(row.cells))};
    const cells=[];
    for(let i=0;i<Number(axes.column_count);i++){
     const key=row['k'+i];
     if(key!=null)cells.push([key,row['v'+i]]);
    }
    return {index:row.pivot_index,cells};
   });
   return {rows:[],columns:query.columns,max_rows:query.max_rows??max_rows,pivot,...candidateCount(packed),...(query.isViewportPivot?{total:rowCount}:{})};
  }
  if(postgres){
   const result=await postgres.read(query,includeTotal?prepare(plan,parameters,true):undefined);
   const {rows,boundaryTie}=finalizeBoundaryTie(result.rows,query.columns,query.boundary_tie);
   return {...result,rows,columns:query.columns,max_rows:query.max_rows,...(boundaryTie?{boundaryTie}:{})};
  }
  const result=await getSqlite().read(query,includeTotal?prepare(plan,parameters,true):undefined);
  const {rows,boundaryTie}=finalizeBoundaryTie(result.rows,query.columns,query.boundary_tie);
  return {rows,columns:query.columns,max_rows:query.max_rows,...(includeTotal?{total:result.total}:{}),...(boundaryTie?{boundaryTie}:{})};
 }};
 return {executor,prepare(plan:unknown,parameters:unknown[],total=false):{sql:string;bindings:unknown[];bindingTypes:string[]}{
  const bindingTypes:string[]=[];
  const {sql,bindings}=prepare(plan,parameters,total,bindingTypes);
  return {sql,bindings,bindingTypes};
 },close:async()=>{await Promise.all([ownedSqlite?.close(),ownedPostgres?.close(),uql?.close()]);}};
}
