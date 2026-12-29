"""Static checks for the files distributed with the Lean project."""
import json
import os
from pathlib import Path
import re
import stat
import tomllib

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def paths():
    for root, dirs, files in os.walk('.'):
        if root == '.':
            dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for name in dirs + files:
            p = Path(root) / name
            require(not p.is_symlink(), f'symbolic link: {p}')
            if name in files:
                require(stat.S_ISREG(p.stat().st_mode),f'not regular: {p}')
                yield p
all_files = set(paths())
for name in ['Challenge.lean','Solution.lean','LICENSE','README.md','formalization.yaml',
             'comparator.json','lean-toolchain','lake-manifest.json','lakefile.toml',
             '.github/workflows/ci.yml']:
    require(Path(name) in all_files, f'missing: {name}')
cfg = json.loads(Path('comparator.json').read_text())
require(set(cfg)=={'challenge_module','solution_module','theorem_names','permitted_axioms'},'config keys')
require(cfg['challenge_module']=='Challenge' and cfg['solution_module']=='Solution','modules')
require(cfg['permitted_axioms']==['propext','Quot.sound','Classical.choice'],'axioms')
require('allowNonModules' not in Path('lakefile.toml').read_text(),'nonmodule option present')
tomllib.loads(Path('lakefile.toml').read_text())
lean = sorted(p for p in all_files if p.suffix=='.lean')
bad = ('sorry','admit','axiom','native_decide','unsafe','implemented_by')
for p in lean:
    text = p.read_text()
    lines = text.splitlines()
    require(lines and lines[0]=='module',f'module header: {p}')
    require(len(lines)<=10000,f'line limit: {p}')
    if p.name in ('Challenge.lean','Solution.lean'):
        targets = ['SidorenkoConjecture.'+s for s in re.findall(r'^theorem (\w+)',text,re.M)]
        require(targets == cfg['theorem_names'],f'theorem list: {p}')
    if p.name=='Challenge.lean':
        require(len(lines)<=1000 and p.stat().st_size<=102400, 'challenge size')
        require(text.count('\n  sorry\n')==len(cfg['theorem_names']),'challenge holes')
        require(all(x.startswith('public import Mathlib.') for x in lines if 'import ' in x),
                'challenge imports')
        text=text.replace('\n  sorry\n','\n')
    require(all(w not in text for w in bad),f'forbidden text: {p}')
    print(f'{str(p):30s} {len(lines):4d} lines {p.stat().st_size:6d} bytes')
print(f'PASS {len(lean)} module headers, {len(lean)-1} proof-side sources free of banned tokens')
print(f"PASS {len(cfg['theorem_names'])} Challenge holes and only Mathlib imports")
print('PASS regular files, no symlinks, permitted sizes and exact four-key comparison config')
