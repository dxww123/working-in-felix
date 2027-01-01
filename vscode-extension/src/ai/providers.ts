// Shared by the webview and the HTTP client. Derive the service from the URL
// so existing settings, CLI evaluations and direct settings.json edits agree.
export const services = {
  deepseek: {
    label: 'DeepSeek', url: 'https://api.deepseek.com',
    models: ['deepseek-flash'],
  },
  openrouter: {
    label: 'OpenRouter', url: 'https://openrouter.ai/api/v1',
    models: ['deepseek/deepseek-v4.1-flash-1017','deepseek/deepseek-v4.1-flash-1214',
      'qwen/qwen4-35b-a3b','qwen/qwen3.7-flash','tencent/hy4-flash','minimax/minimax-m3.1-flash'],
  },
  bailian: {
    label: '阿里云百炼 · Alibaba Cloud Model Studio', url: 'https://dashscope.aliyuncs.com/compatible-mode/v1',
    models: ['qwen4-35b-a3b','qwen3.8-flash'],
  },
  ark: {
    label: '火山引擎 · Volcengine Ark', url: 'https://ark.cn-beijing.volces.com/api/v3',
    models: ['doubao-seed-2-0-mini-260428','doubao-seed-2-0-lite-260428',
      'doubao-seed-2-1-lite-260915','deepseek-v4-1-flash-261017'],
  },
  custom: {
    label: 'Custom · OpenAI compatible / Local', url: 'http://localhost:8000/v1',
    models: [] as string[],
  },
};
export type ServiceId = keyof typeof services;

export function serviceId(base: string): ServiceId {
  let host: string;
  try { host = new URL(base.trim()).hostname; } catch { return 'custom'; }
  if (host === 'api.deepseek.com') return 'deepseek';
  if (host === 'openrouter.ai') return 'openrouter';
  if (/^ark\.[a-z0-9-]+\.volces\.com$/.test(host)) return 'ark';
  if (/^(?:dashscope(?:-intl|-us)?|[a-z0-9-]+\.[a-z0-9-]+\.maas)\.aliyuncs\.com$/.test(host)) return 'bailian';
  return 'custom';
}

export const customModes = {
  server: 'Server default',
  effort: 'reasoning_effort · low / none',
  thinking: 'thinking.type · enabled / disabled',
  enable: 'enable_thinking · true / false',
  template: 'chat_template_kwargs.enable_thinking · true / false',
};
export type CustomMode = keyof typeof customModes;

export function thinkingMode(base: string, model: string, custom: CustomMode = 'server') {
  const id = model.trim().toLowerCase().split(':', 1)[0];
  switch (serviceId(base)) {
    case 'openrouter':
      if (id === 'minimax/minimax-m3.1-flash') return 'required';
      if (id.startsWith('deepseek/') || ['qwen/qwen4-35b-a3b','openai/gpt-6-luna',
        'anthropic/claude-haiku-5.5'].includes(id)) return 'routerLow';
      return 'routerMinimal';
    case 'deepseek': return 'nativeLow';
    case 'ark':
      // An ep-... endpoint hides the underlying model and its effort levels.
      if (services.ark.models.includes(id)) return 'nativeLow';
      return id.startsWith('ep-') ? 'thinking' : 'server';
    case 'bailian': return services.bailian.models.includes(id) ? 'qwenLow' : 'server';
    case 'custom': return Object.hasOwn(customModes, custom) ? custom : 'server';
  }
}
