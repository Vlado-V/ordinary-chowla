from pathlib import Path
import sys
part=int(sys.argv[1])
root=Path('LeanPool/GeneralizedRiemannHypothesis')
files=sorted(root.rglob('*.lean'))
groups=[[],[],[],[]]
volumes=[0,0,0,0]
for p in files:
 start=2 if 'Lib' in p.parts else 0
 dest=start if volumes[start] < (30000 if start==0 else 57000) else start+1
 w=len(p.read_text().splitlines())
 volumes[dest]+=w
 groups[dest].append((p,w))
print('Modules and source volumes',list(zip(map(len,groups),volumes)))
assert sum(map(len,groups))==800
batch=[]
count=0
size=0
for p,w in groups[part]:
 batch.append('.'.join(p.with_suffix('').parts))
 size+=w
 if size>=8500 or p==groups[part][-1][0]:
  Path('batch-'+str(count)+'.txt').write_text('\n'.join(batch)+'\n')
  print(count,batch[0],batch[-1],len(batch),size)
  size=0
  count+=1
  batch=[]
