import { thinkingMode, type CustomMode } from './providers';

export interface Service {
  baseUrl: string;
  model: string;
  openRouterProvider?: string;
  thinking?: boolean;
  customThinking?: CustomMode;
  maxTokens: number;
  timeoutMs: number;
}

export class ServiceError extends Error {}

export interface CompletionUsage {
  prompt_tokens?: number;
  prompt_tokens_details?: { cached_tokens?: number };
  completion_tokens?: number;
  completion_tokens_details?: { reasoning_tokens?: number };
  cost?: number;
}

export function providerOptions(url: string, provider?: string) {
  const slug = provider?.trim().toLowerCase();
  if (!slug || new URL(url).hostname !== 'openrouter.ai') return {};
  if (!/^[a-z0-9][a-z0-9._-]*(?:\/[a-z0-9][a-z0-9._-]*)*$/.test(slug)) {
    throw new ServiceError('Use one OpenRouter provider slug such as relace/fp4.');
  }
  // A pinned provider must never silently switch when overloaded.
  return { provider: { only: [slug], order: [slug], allow_fallbacks: false, require_parameters: true } };
}

export function reasoningOptions(url: string, model: string, thinking = true, custom?: CustomMode) {
  const mode = thinkingMode(url,model,custom);
  switch (mode) {
    case 'required':
    case 'routerLow':
    case 'routerMinimal': {
      if (mode === 'required' && !thinking) {
        throw new ServiceError('MiniMax M3.1 Flash requires reasoning. Enable thinking or choose another model.');
      }
      const effort = !thinking ? 'none' : mode === 'routerMinimal' ? 'minimal' : 'low';
      return { reasoning: { effort, exclude: true } };
    }
    case 'nativeLow':
      return thinking ? { thinking: { type: 'enabled' }, reasoning_effort: 'low' }
        : { thinking: { type: 'disabled' } };
    case 'qwenLow':
      return thinking ? { enable_thinking: true, reasoning_effort: 'low' } : { enable_thinking: false };
    case 'effort': return { reasoning_effort: thinking ? 'low' : 'none' };
    case 'thinking': return { thinking: { type: thinking ? 'enabled' : 'disabled' } };
    case 'enable': return { enable_thinking: thinking };
    case 'template': return { chat_template_kwargs: { enable_thinking: thinking } };
    case 'server': return {};
  }
}

export function endpoint(base: string): string {
  let url: URL;
  try { url = new URL(base.trim()); } catch { throw new ServiceError('Set a valid AI Base URL.'); }
  const local = ['localhost','127.0.0.1','[::1]'].includes(url.hostname);
  if ((url.protocol !== 'https:' && !(local && url.protocol === 'http:')) ||
      url.username || url.password || url.search || url.hash) {
    throw new ServiceError('Use HTTPS or localhost HTTP without credentials, query or fragment.');
  }
  url.pathname = url.pathname.replace(/\/+$/, '').replace(/\/chat\/completions$/, '') + '/chat/completions';
  return url.href;
}

export async function complete(service: Service, key: string | undefined, system: string,
  user: string, cancellation: AbortSignal,
  onUsage?: (usage: CompletionUsage, finishReason?: string, route?: {provider?: string; model?: string}) => void): Promise<string> {
  const url = endpoint(service.baseUrl);
  if (!service.model.trim()) throw new ServiceError('Set an AI model name.');
  if (!key && !['localhost','127.0.0.1','[::1]'].includes(new URL(url).hostname)) {
    throw new ServiceError('Set a Felix API key for this endpoint first.');
  }
  const controller = new AbortController();
  const cancel = () => controller.abort();
  cancellation.throwIfAborted();
  cancellation.addEventListener('abort', cancel, { once: true });
  const timer = setTimeout(cancel, service.timeoutMs);
  try {
    const response = await fetch(url, {
      method: 'POST', redirect: 'error', signal: controller.signal,
      headers: { 'Content-Type': 'application/json', ...(key ? { Authorization: 'Bearer ' + key } : {}) },
      body: JSON.stringify({
        model: service.model, max_tokens: service.maxTokens, stream: false,
        ...reasoningOptions(url, service.model, service.thinking, service.customThinking),
        ...providerOptions(url, service.openRouterProvider),
        messages: [{ role: 'system', content: system }, { role: 'user', content: user }],
      }),
    });
    if (!response.ok) {
      await response.body?.cancel();
      if (response.status === 404 && new URL(url).hostname === 'ark.cn-beijing.volces.com') {
        throw new ServiceError('Ark HTTP 404. Check model access or enter an active endpoint ID (ep-…).');
      }
      throw new ServiceError('AI service HTTP ' + response.status);
    }
    const data = await response.json() as { usage?: CompletionUsage; provider?: string; model?: string;
      choices?: { message?: { content?: unknown }; finish_reason?: string }[] };
    const choice = data?.choices?.[0];
    onUsage?.(data?.usage ?? {}, choice?.finish_reason, { provider: data?.provider, model: data?.model });
    if (choice?.finish_reason === 'length') return '';
    if (typeof choice?.message?.content !== 'string') throw new ServiceError('Invalid AI service response.');
    return choice.message.content;
  } catch (e) {
    if (e instanceof ServiceError) throw e;
    throw new ServiceError(controller.signal.aborted ? 'AI request timed out or cancelled.' : 'AI request failed. Check your connection and URL.');
  } finally {
    clearTimeout(timer);
    cancellation.removeEventListener('abort', cancel);
  }
}
