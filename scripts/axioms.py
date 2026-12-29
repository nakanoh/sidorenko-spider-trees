"""Read exactly the Comparator list. Reject missing names or unexpected dependencies."""
import json
import re
import subprocess
from pathlib import Path

cfg = json.loads(Path('comparator.json').read_text())
targets = cfg['theorem_names']
permitted = {'propext','Quot.sound','Classical.choice'}
if set(cfg['permitted_axioms']) != permitted or not targets or len(set(targets)) != len(targets):
    raise SystemExit('Unexpected configuration')
source = 'module\nimport Solution\n' + ''.join(f'#print axioms {name}\n' for name in targets)
print('$ lake env lean --stdin\n' + source, flush=True)
r = subprocess.run(['lake','env','lean','--stdin'], input=source, text=True,
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(r.stdout, end='')
if r.returncode:
    raise SystemExit(r.returncode)
for name in targets:
    found = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", r.stdout)
    if len(found) != 1 or set(x.strip() for x in found[0].split(',')) != permitted:
        raise SystemExit('Unexpected dependency report for ' + name)
print(f'PASS {len(targets)}/{len(targets)} exact three-element dependency sets')
