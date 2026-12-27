import { resolve as pathResolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import type { ResultColumn } from '@local/dari-core';

export type UqlResultColumn = ResultColumn & {wire_encoding?: 'epoch_millis' | null};

/** 一条已绑定的 UQL 查询：`?` 为纯位置占位符，`bindings` 按出现顺序展开。 */
export interface UqlQuery {
  sql: string;
  bindings: unknown[];
  /** Pivot 明细和概览传入当前 SQL 的打包结果列，含时间编码与统计列 */
  columns?: UqlResultColumn[];
  max_rows?: number;
}

/** 一页远端结果；`total` 是与分页查询同一快照内的精确行数。 */
export interface UqlPage {
  rows: Record<string, unknown>[];
  total?: number;
}

/**
 * UQL 远端执行端口。实现由集成方提供，本仓库只定义契约。
 *
 * 引擎必须支持模型渲染出的 UQL 函数、窗口函数和纯位置绑定；`read` 原生异步返回 `Promise<UqlPage>`，
 * I/O 等待期间不占用执行线程（兼容同步返回，宿主统一 `await`）。行数不得超过已证明的上界，宿主会复核。
 */
export interface UqlExecutor {
  /** 在同一只读快照内执行分页查询；给出 `count` 时同时执行精确计数 */
  read(page: UqlQuery, count?: UqlQuery): Promise<UqlPage> | UqlPage;
  /** 释放连接与线程；可被重复调用 */
  close(): Promise<void>;
}

/** `dari.uqlExecutor` 指向的模块须导出的工厂。 */
export type OpenUqlExecutor = (options: { model?: string }) => UqlExecutor | Promise<UqlExecutor>;

function assertExecutor(value: unknown): UqlExecutor {
  if (!value || typeof value !== 'object') throw new Error('openUqlExecutor must return a UqlExecutor');
  const executor = value as Partial<UqlExecutor>;
  if (typeof executor.read !== 'function' || typeof executor.close !== 'function') {
    throw new Error('UqlExecutor must provide read() and close()');
  }
  return executor as UqlExecutor;
}

export async function loadUqlExecutorFactory(path: string): Promise<OpenUqlExecutor> {
  const module: Record<string, unknown> = await import(pathToFileURL(pathResolve(path)).href);
  if (typeof module.openUqlExecutor !== 'function') throw new Error('UQL executor module must export openUqlExecutor(options)');
  return module.openUqlExecutor as OpenUqlExecutor;
}

/** 按模块路径加载执行器；路径为空时返回 undefined，由调用方决定是否允许。 */
export async function loadUqlExecutor(path: string | undefined, options: { model?: string } = {}): Promise<UqlExecutor | undefined> {
  if (!path) return undefined;
  const open = await loadUqlExecutorFactory(path);
  return assertExecutor(await open(options));
}
