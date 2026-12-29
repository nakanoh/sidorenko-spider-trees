"""Compile a positive control and nine one-edit variants with identical imports.
Every variant is elaborated separately. Neither the source nor its object files are changed.
"""
from pathlib import Path
import subprocess
import sys

original = Path('Solution.lean').read_text()
cases = [
    ('length-zero-allowed', 'hp : ∀ n ∈ l, 0 < n', 'hp : ∀ n ∈ l, 0 ≤ n'),
    ('weaken-coefficient', '16 * (2 ^ l.length', '15 * (2 ^ l.length'),
    ('four-66', '67 ≤ l.sum', '66 ≤ l.sum'),
    ('five-148', '149 ≤ l.sum', '148 ≤ l.sum'),
    ('six-315', '316 ≤ l.sum', '315 ≤ l.sum'),
    ('even-offset-159', 'then 160 else 216', 'then 159 else 216'),
    ('odd-offset-215', 'then 160 else 216', 'then 160 else 215'),
    ('reverse-order', 'hs : l.Pairwise (· ≤ ·)', 'hs : l.Pairwise (· ≥ ·)'),
    ('reverse-density', 'homDensity D G ≤', 'homDensity D G ≥'),
]
def check(text):
    return subprocess.run(['lean','--stdin'],input=text,text=True,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
r = check(original)
print('control: lean --stdin < Solution.lean, exit =', r.returncode, flush=True)
if r.returncode:
    sys.exit(r.stdout)
for name,old,new in cases:
    if old not in original:
        sys.exit('missing mutation site: ' + name)
    line = original[:original.index(old)].count('\n') + 1
    variant = original.replace(old,new,1)
    print(f'\n{name}, line {line}: {old!r} replaced by {new!r}', flush=True)
    r = check(variant)
    print(r.stdout.rstrip())
    if r.returncode != 1 or 'error' not in r.stdout or 'unknown module' in r.stdout.lower():
        sys.exit('unexpected result: ' + name)
    print('REJECTED by Lean, exit = 1', flush=True)
print(f'PASS control accepted and {len(cases)}/{len(cases)} changed statements rejected')
