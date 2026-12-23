"""Compare how the two import environments elaborate the standalone statement text.
This diagnostic checks statement consistency only and never checks or changes a proof.
"""
import difflib, json, re, subprocess
from pathlib import Path
src=Path("Challenge.lean").read_text()
sol=Path("Solution.lean").read_text()
def imports(txt):
    return re.findall(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)",txt,re.M)
seen=set()
external=[]
def visit(name):
    if name in seen:return
    seen.add(name)
    if name.startswith("Mathlib."):
        external.append(name);return
    f=Path(name.replace('.','/')+'.lean')
    for imp in imports(f.read_text()): visit(imp)
visit("LeanPool.OrdinaryChowla.Correlations")
print("Mathlib imports from the dependencies",len(external),flush=True)
head=sol[sol.index('module\n'):sol.index('import LeanPool.OrdinaryChowla.Correlations')]
targets=src[src.index("open Filter ArithmeticFunction"):]
private=''.join('import '+n+'\n' for n in external)
extra="public import Mathlib.Analysis.CStarAlgebra.Classes\npublic import Mathlib.Algebra.Ring.Periodic\n"
allmath='public import Mathlib\n'
def fixture(imports):
    return head+imports+'\npublic section\n\n'+targets
def broad(txt):
    return txt.replace('module\n','module\n'+allmath,1)
versions={
    'CurrentChallenge':src,
    'CurrentPublic':fixture(''),
    'CurrentExpanded':fixture(private),
    'NarrowChallenge':src.replace(extra,''),
    'AlignedPublic':fixture(extra),
    'AlignedExpanded':fixture(extra+private),
    'FullChallenge':broad(src),
    'FullExpanded':broad(fixture(private)),
}
names=['OAI.Erdos3.cubeShift','OAI.Erdos3.cubeVertex','OAI.Erdos3.SupportedCube','OrdinaryChowla.intervalWindow','OrdinaryChowla.vertex','OrdinaryChowla.Cube','OrdinaryChowla.intervalNorm']+json.loads(Path('comparator.json').read_text())['theorem_names']
dump="""import MODULE
import Lean
open Lean Elab Command
run_cmd do
  for n in [NAMES] do
    let some ci := (← getEnv).find? n | throwError "missing {n}"
    let file := "MODULE-" ++ n.toString
    IO.FS.writeFile (file ++ ".type") (reprStr ci.type)
    if let .defnInfo v := ci then
      IO.FS.writeFile (file ++ ".value") (reprStr v.value)
""".replace('NAMES',', '.join('`'+n for n in names))
def compare(a,b):
    diffs=[]
    for f in sorted(Path('.').glob(a+'-*.*')):
        g=Path(b+f.name[len(a):])
        if f.read_bytes()!=g.read_bytes():
            diffs.append(f.name[len(a)+1:])
            d=[line.strip() for line in difflib.unified_diff(f.read_text().splitlines(),g.read_text().splitlines(),n=1) if line.startswith(('-','+'))]
            print('difference',f.name,g.name,*d[2:20],sep='\n')
    print('RESULT',a,b,'differences',diffs,flush=True)
for nm,txt in versions.items():
    print(nm,flush=True)
    f=Path(nm+'.lean');f.write_text(txt)
    o=Path('.lake/build/lib/lean')/(nm+'.olean')
    subprocess.run(['lake','env','lean','-j2','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-o',str(o),str(f)],check=True)
    Path('ReadTypes.lean').write_text(dump.replace('MODULE',nm))
    subprocess.run(['lake','env','lean','ReadTypes.lean'],check=True)
    assert len(list(Path('.').glob(nm+'-*.type')))==len(names)
    if nm!='CurrentChallenge':compare('CurrentChallenge',nm)
compare('NarrowChallenge','CurrentPublic')
compare('NarrowChallenge','CurrentExpanded')
compare('FullChallenge','FullExpanded')
