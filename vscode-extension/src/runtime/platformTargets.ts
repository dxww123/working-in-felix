export type VsCodePlatformTarget =
  | 'win32-x64'
  | 'win32-arm64'
  | 'linux-x64'
  | 'linux-arm64'
  | 'darwin-x64'
  | 'darwin-arm64';

export interface PlatformBinarySpec {
  target: VsCodePlatformTarget;
  felixExe: string;
  fallbackTargets: VsCodePlatformTarget[];
}

export const PLATFORM_SPECS: Record<VsCodePlatformTarget, PlatformBinarySpec> = {
  'win32-x64': {
    target: 'win32-x64',
    felixExe: 'felix.exe',
    fallbackTargets: [],
  },
  'win32-arm64': {
    target: 'win32-arm64',
    felixExe: 'felix.exe',
    fallbackTargets: ['win32-x64'],
  },
  'linux-x64': {
    target: 'linux-x64',
    felixExe: 'felix',
    fallbackTargets: [],
  },
  'linux-arm64': {
    target: 'linux-arm64',
    felixExe: 'felix',
    fallbackTargets: [],
  },
  'darwin-x64': {
    target: 'darwin-x64',
    felixExe: 'felix',
    fallbackTargets: [],
  },
  'darwin-arm64': {
    target: 'darwin-arm64',
    felixExe: 'felix',
    fallbackTargets: ['darwin-x64'],
  },
};

export function resolveCurrentPlatformTarget(
  platform: string = process.platform,
  arch: string = process.arch,
): VsCodePlatformTarget | undefined {
  const key = `${platform}-${arch}` as VsCodePlatformTarget;
  return key in PLATFORM_SPECS ? key : undefined;
}

export function candidatePlatformTargets(
  platform: string = process.platform,
  arch: string = process.arch,
): VsCodePlatformTarget[] {
  const primary = resolveCurrentPlatformTarget(platform, arch);
  if (!primary) {
    return [];
  }
  return [primary, ...PLATFORM_SPECS[primary].fallbackTargets];
}
