"""Validate against a fixed version of the upstream v0.4 JSON Schema."""
import hashlib
import json
from pathlib import Path
import sys
import urllib.request
import jsonschema
import yaml

commit = '99c678e569c7c4c0772db297c5ddd5e4c9b6322e'
url = f'https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/{commit}/schema/v0.4.schema.json'
if len(sys.argv)==2:
    data = Path(sys.argv[1]).read_bytes()
else:
    with urllib.request.urlopen(url, timeout=60) as response:
        data = response.read()
digest = hashlib.sha256(data).hexdigest()
print(url, '\nSHA256',digest)
if digest != '25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce':
    raise SystemExit('Schema checksum mismatch')
class ExactLoader(yaml.SafeLoader):
    def construct_mapping(self,node,deep=False):
        obj = super().construct_mapping(node,deep)
        if len(node.value)!=len(obj):
            raise ValueError('Duplicate keys')
        return obj
doc = yaml.load(Path('formalization.yaml').read_text(), Loader=ExactLoader)
jsonschema.validate(doc, json.loads(data))
config = json.loads(Path('comparator.json').read_text())
if doc['version'] != 'v0.4' or doc['project']['license'] != 'Apache-2.0':
    raise SystemExit('Metadata mismatch')
if not doc['project']['responsible_maintainers'] or not doc['classification']['arxiv']:
    raise SystemExit('Missing provenance')
if [r['declaration'] for r in doc['status']['main_results']] != config['theorem_names']:
    raise SystemExit('Wrong list of main results')
if doc['status']['axioms'] != config['permitted_axioms']:
    raise SystemExit('Wrong axiom list')
if not all(r['axioms']==config['permitted_axioms'] and r['sorry_count']==0 and
           not r['literature_dependencies'] for r in doc['status']['main_results']):
    raise SystemExit('Wrong proof metadata')
print('PASS formalization.yaml v0.4, complete main result list, provenance, axiom list')

if doc['project']['authors'] != ['Hirofumi Nakano']:
    raise SystemExit('Unexpected project.authors')
if doc['project']['responsible_maintainers'] != ['Hirofumi Nakano']:
    raise SystemExit('Unexpected project.responsible_maintainers')
if '\u306a\u304b\u306e' in Path('README.md').read_text(encoding='utf-8'):
    raise SystemExit('README contains the previous display name')
license_text = Path('LICENSE').read_text(encoding='utf-8')
if 'Copyright 2026 Hirofumi Nakano' not in license_text:
    raise SystemExit('Missing copyright attribution')
if '[yyyy]' in license_text:
    raise SystemExit('Unfilled year in LICENSE')
print('PASS authors, responsible_maintainers, README name, copyright, LICENSE year')
