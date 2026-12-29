"""Read an archive without executing anything from it. Verify all members after extraction."""
import hashlib
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tempfile
import zipfile

def check(ok, msg):
    if not ok:
        raise SystemExit(msg)

zip_path = Path(sys.argv[1])
print(zip_path.name, zip_path.stat().st_size, 'bytes')
print('SHA256',hashlib.sha256(zip_path.read_bytes()).hexdigest())
with tempfile.TemporaryDirectory() as target, zipfile.ZipFile(zip_path) as z:
    names = set()
    for item in z.infolist():
        name = item.filename
        p = PurePosixPath(name)
        check(p.parts and not p.is_absolute() and '..' not in p.parts and str(p)==name and
              not any(c in name for c in ('\\',':','\r','\n','\x00')), 'bad path '+name)
        check(stat.S_ISREG(item.external_attr>>16),'non-regular entry '+name)
        check(name not in names,'duplicate entry '+name)
        names.add(name)
    check({'Challenge.lean','Solution.lean','comparator.json','formalization.yaml','LICENSE',
           'README.md','SHA256SUMS'} <= names, 'missing files at archive root')
    check(z.testzip() is None,'bad ZIP CRC')
    print('PASS CRCs,',len(names),'regular entries, 0 unsafe paths, 0 duplicate names')
    z.extractall(target)
    base = Path(target)
    items = list(base.rglob('*'))
    check(not any(p.is_symlink() for p in items),'link after extraction')
    disk = {p.relative_to(base).as_posix() for p in items if p.is_file()}
    check(disk==names,'entry list mismatch')
    seen = set()
    for row in (base/'SHA256SUMS').read_text().splitlines():
        m = re.fullmatch('([0-9a-f]{64})  (.+)',row)
        check(m, 'manifest syntax')
        digest, name = m.groups()
        check(name in disk and name not in seen,'bad manifest name '+name)
        seen.add(name)
        check(digest == hashlib.sha256((base/name).read_bytes()).hexdigest(), 'hash mismatch '+name)
    check(seen == disk - {'SHA256SUMS'},'incomplete manifest')
    print(f'PASS {len(seen)}/{len(disk)-1} SHA256SUMS after separate extraction, 0 symlinks')
    lean = sorted(base.rglob('*.lean'))
    for p in lean:
        lines = p.read_text().splitlines()
        check(lines and lines[0]=='module' and len(lines)<=10000,'invalid Lean file '+p.name)
        if p.name=='Challenge.lean':
            check(len(lines)<=1000 and p.stat().st_size<=102400,'oversize challenge')
            print('PASS Challenge.lean',len(lines),'lines',p.stat().st_size,'bytes')
    print('PASS headers and size limits on',len(lean),'Lean modules')
