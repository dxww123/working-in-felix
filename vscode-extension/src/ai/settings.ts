import * as vscode from 'vscode';
import { createHash } from 'node:crypto';
import { customModes, type CustomMode } from './providers';
import { complete, endpoint, providerOptions, reasoningOptions, ServiceError, type Service } from './client';

export interface AiSettings extends Service {
  enabled: boolean;
  delayMs: number;
}

export function readAI(): AiSettings {
  const cfg = vscode.workspace.getConfiguration('felix.ai');
  return {
    enabled: cfg.get('enabled', false),
    baseUrl: cfg.get('baseUrl', 'https://api.deepseek.com'),
    model: cfg.get('model', 'deepseek-flash'),
    openRouterProvider: cfg.get('openRouterProvider', ''),
    thinking: cfg.get('thinking', true),
    customThinking: cfg.get<CustomMode>('customThinking', 'server'),
    maxTokens: cfg.get('maxTokens', 256),
    delayMs: cfg.get('delayMs', 400),
    timeoutMs: cfg.get('timeoutMs', 5000),
  };
}

export function secretId(address: string): string {
  return 'felix.ai.' + createHash('sha256').update(endpoint(address)).digest('hex');
}

export function errorText(error: unknown): string {
  return error instanceof ServiceError ? error.message : 'AI unavailable. Check Felix settings.';
}

export async function editEndpointKey(context: vscode.ExtensionContext, address: string, action: 'setKey' | 'clearKey') {
  const id = secretId(address);
  if (action === 'clearKey') {
    const confirm = await vscode.window.showWarningMessage(
      'Clear the Felix API key for ' + endpoint(address) + '?', { modal: true }, 'Clear key');
    if (confirm === 'Clear key') await context.secrets.delete(id);
    return;
  }
  const key = await vscode.window.showInputBox({
    password: true, ignoreFocusOut: true, title: 'Felix API key for ' + endpoint(address),
    prompt: 'Stored by VS Code SecretStorage for this endpoint only.',
  });
  if (key?.trim()) await context.secrets.store(id, key.trim());
}

export function registerAiSettings(context: vscode.ExtensionContext): void {
  const register = (id: string, run: (cfg: AiSettings, id: string) => Promise<void>) => {
    context.subscriptions.push(vscode.commands.registerCommand('felix.ai.' + id, async () => {
      try {
        const cfg = readAI();
        await run(cfg, secretId(cfg.baseUrl));
      } catch (e) { void vscode.window.showErrorMessage('Felix: ' + errorText(e)); }
    }));
  };
  register('setKey', cfg => editEndpointKey(context, cfg.baseUrl, 'setKey'));
  register('clearKey', cfg => editEndpointKey(context, cfg.baseUrl, 'clearKey'));
  register('test', async (cfg, id) => {
    const key = await context.secrets.get(id);
    const result = await complete(cfg, key, 'Reply with OK only.', 'Connection test.', new AbortController().signal);
    if (!result.trim()) throw new ServiceError('Model returned no text. Check the model and token limit.');
    void vscode.window.showInformationMessage('Felix: AI connection succeeded.');
  });
}

export async function saveAI(values: Record<string, unknown>): Promise<void> {
  const baseUrl = String(values.baseUrl ?? '').trim();
  const model = String(values.model ?? '').trim();
  const openRouterProvider = String(values.openRouterProvider ?? '').trim().toLowerCase();
  const enabled = values.enabled === true;
  const thinking = values.thinking !== false;
  const customThinking = String(values.customThinking ?? 'server') as CustomMode;
  if (!Object.hasOwn(customModes, customThinking)) throw new ServiceError('Invalid thinking protocol.');
  const delayMs = Math.round(Number(values.delayMs));
  const timeoutMs = Math.round(Number(values.timeoutMs));
  const maxTokens = Math.round(Number(values.maxTokens));
  if (baseUrl || enabled) {
    const url = endpoint(baseUrl);
    providerOptions(url, openRouterProvider);
    reasoningOptions(url, model, thinking, customThinking);
  }
  if (enabled && !model) throw new ServiceError('Set an AI model name.');
  if (!(delayMs >= 100 && delayMs <= 5000)) throw new ServiceError('Choose a delay between 100 and 5000 ms.');
  if (!(timeoutMs >= 500 && timeoutMs <= 60000)) throw new ServiceError('Choose a timeout between 500 and 60000 ms.');
  if (!(maxTokens >= 16 && maxTokens <= 2048)) throw new ServiceError('Choose a token limit between 16 and 2048.');
  const cfg = vscode.workspace.getConfiguration('felix.ai');
  if (cfg.get('enabled')) await cfg.update('enabled', false, vscode.ConfigurationTarget.Global);
  for (const [field, value] of Object.entries({ baseUrl, model, openRouterProvider, thinking, customThinking, delayMs, timeoutMs, maxTokens, enabled })) {
    await cfg.update(field, value, vscode.ConfigurationTarget.Global);
  }
}
