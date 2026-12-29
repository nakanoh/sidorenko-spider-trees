"""Verify the upstream pin, source oracles and statement alignment.
Optionally supply two already downloaded files in the indicated order.
"""
import hashlib
import json
import sys
import urllib.request
from pathlib import Path

def require(test,msg):
    if not test:
        raise SystemExit(msg)

scope = json.loads(Path("audit/scope.json").read_text())
cert = json.loads(Path("audit/spider/certificate.json").read_text())
commit = 'd3dbc6f0a6e87ee69238d653b045db30ca5a6c63'
require(commit == cert['commit'] and cert['file'] == scope['path'], 'pin changed')
require(len(sys.argv) in (1,3), 'usage: python3 scripts/upstream.py [Sidorenko-source Tournament-source]')
print("google-deepmind/formal-conjectures",commit)
def read(i,path,size,sha1,sha256):
    if len(sys.argv) == 3:
        data = Path(sys.argv[i]).read_bytes()
    else:
        url = f'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{commit}/{path}'
        with urllib.request.urlopen(url,timeout=60) as response:
            data = response.read()
    blob = hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
    digest = hashlib.sha256(data).hexdigest()
    print(path,len(data),'B\nGit blob',blob,'\nSHA256',digest)
    require((len(data),blob,digest) == (size,sha1,sha256), 'upstream bytes changed')
    return data.decode()
up = read(1,scope['path'],scope['bytes'],scope['blob_sha1'],scope['sha256'])
api = read(2,'FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean',2841,
    'b092b9348375ba18f40a0f0fa5c600e965deb69e','48c6894512423a2b58125a5ec304ad3abe045d15ed8acee5af4374723f50a2a7')
local = Path('Spider/Tournament.lean').read_text()
require(local == 'module\n'+api.replace('\nmodule\n','\n',1),'Digraph declarations changed')
print('PASS Tournament.lean is byte-identical after moving module to the first line')
start = 'theorem tournament_anti_sidorenko_trees_conjecture :'
require(up.splitlines()[153] == start,'target line mismatch')
st = up.split(start,1)[1].split(' := by',1)[0]
for module in ('Challenge','Solution'):
    text = Path(module+'.lean').read_text()
    goal = text.split('theorem tournament_anti_sidorenko_trees_of_spider :',1)[1].split(' := by',1)[0]
    restriction = '      Covered T →\n'
    require(goal.count(restriction)==1 and st == goal.replace(restriction,''),'statement mismatch')
    print('PASS',module,'matches lines 154–162 with only the added Covered T premise')
    if module=='Challenge':
        for name in ('Tournament','Model','Patterns','Conclusion'):
            body=Path(f'Spider/{name}.lean').read_text().split('@[expose] public section')[1].strip()
            require(body in text, 'unmatched definitions: '+name)
        print('PASS Challenge contains all four definition blocks verbatim')
print('PASS',cert['declaration'])
