from pathlib import Path
import re
root=Path('.lake/build/lib/lean')
p=Path('LeanPool/GeneralizedRiemannHypothesis')
fs=sorted(p.rglob('*.lean'))
def exists(f):
 return (root/f.with_suffix('.olean')).exists()
def imports(f):
 return [Path(s.replace('.','/')+'.lean') for s in re.findall(r'^(?:public |meta |private )*import (?:all )?(LeanPool\.[\w.]+)',f.read_text(),re.M)]
missing=[f for f in fs if not exists(f)]
front=[f for f in missing if all(exists(i) for i in imports(f))]
print('compiled',len(fs)-len(missing),'missing',len(missing),'blocked at',len(front))
for f in front:print(f)
Path('frontier.txt').write_text(''.join(str(f)+'\n' for f in front))
