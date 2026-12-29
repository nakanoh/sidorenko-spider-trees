"""Run from the project root with lake env python3 scripts/replay.py."""
from pathlib import Path
import os
import subprocess

root = Path.cwd()
files = sorted(p for p in [*root.glob('*.lean'), *root.glob('Spider/**/*.lean')] if '.lake' not in p.parts and '.git' not in p.parts)
modules = ['.'.join(p.relative_to(root).with_suffix('').parts) for p in files]
if not {'Solution', 'Challenge'}.issubset(modules):
    raise SystemExit('Missing principal modules')
for name in modules:
    cmd = ['leanchecker', '--verbose', name]
    print('$', *cmd, flush=True)
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env={**os.environ, 'LEAN_NUM_THREADS': '1'})
    print(result.stdout, end='', flush=True)
    if result.returncode or ('replaying ' + name) not in result.stdout.splitlines():
        raise SystemExit(f'{name} replay failed, exit = {result.returncode}')
    print('exit = 0', flush=True)
print(f'PASS {len(modules)}/{len(modules)} modules in separate processes')
