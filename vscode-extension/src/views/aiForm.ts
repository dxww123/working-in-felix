/// <reference lib="dom" />
import { serviceId, services, thinkingMode, type ServiceId, type CustomMode } from '../ai/providers';

const input = (id: string) => document.getElementById(id) as HTMLInputElement;
const provider = input('aiService');
const base = input('aiBase');
const model = input('aiModel');
const route = input('aiRouterProvider');
const thinking = input('aiThinking');
const protocol = input('aiProtocol');
const initialUrl = base.value;
let selected = serviceId(initialUrl);
let lastModel = model.value;
let preferredThinking = thinking.checked;
const drafts = new Map<ServiceId, {url:string; model:string; route:string; protocol:string}>();

function refreshThinking() {
  const mode = thinkingMode(base.value, model.value, protocol.value as CustomMode);
  input('aiThinkingOptions').hidden = mode === 'server';
  thinking.disabled = mode === 'required';
  thinking.checked = thinking.disabled || preferredThinking;
  const effort = mode === 'routerMinimal' ? 'minimal' : 'low';
  const adjustable = ['nativeLow','qwenLow','effort','routerMinimal','routerLow'].includes(mode);
  input('aiThinkingHint').textContent = mode === 'required'
    ? 'MiniMax M3.1 Flash requires thinking on OpenRouter. Effort is low.'
    : !thinking.checked ? 'Request a reply without thinking.'
    : (adjustable ? 'Requested effort is ' + effort + '. ' : 'The model sets its own effort. ') +
      'Thinking may use the output budget. If replies are empty, try 2048 tokens and a 15000 ms timeout.';
  input('aiManaged').hidden = mode !== 'server';
}

function refresh() {
  provider.value = selected;
  input('aiRouterOptions').hidden = selected !== 'openrouter';
  input('aiProtocolRow').hidden = selected !== 'custom';
  input('aiModels').replaceChildren(...services[selected].models.map(id => new Option(id,id)));
  input('aiServiceHint').textContent = {
    openrouter: 'Use a full model ID and optionally pin one upstream provider.',
    deepseek: 'Use a DeepSeek API key and model ID.',
    bailian: 'Beijing endpoint. You can paste your workspace’s compatible-mode/v1 URL for another region.',
    ark: 'Use a model enabled in your Ark account or paste its endpoint ID (ep-…).',
    custom: 'Enter an OpenAI-compatible Chat Completions base URL. Localhost accepts HTTP and can run without a key.',
  }[selected];
  const changed = base.value.trim() !== initialUrl;
  input('aiTest').disabled = changed;
  input('aiSaveHint').hidden = !changed;
  lastModel = model.value;
  refreshThinking();
}

provider.addEventListener('change', () => {
  drafts.set(selected,{url:base.value, model:model.value, route:route.value, protocol:protocol.value});
  selected = provider.value as ServiceId;
  const saved = drafts.get(selected);
  base.value = saved?.url ?? services[selected].url;
  model.value = saved?.model ?? services[selected].models[0] ?? '';
  route.value = saved?.route ?? (selected === 'openrouter' ? 'cohere/fp8' : '');
  protocol.value = saved?.protocol ?? 'server';
  refresh();
});
base.addEventListener('input', () => {
  const next = serviceId(base.value);
  if (next !== selected) {
    if (services[selected].models.includes(model.value)) model.value = services[next].models[0] ?? '';
    route.value = '';
    protocol.value = 'server';
    selected = next;
  }
  refresh();
});
model.addEventListener('input', () => {
  if (lastModel !== model.value && selected === 'openrouter') route.value = '';
  lastModel = model.value;
  refreshThinking();
});
protocol.addEventListener('change',refreshThinking);
thinking.addEventListener('change', () => {
  preferredThinking = thinking.checked;
  refreshThinking();
});
refresh();
