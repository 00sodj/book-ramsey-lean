"""Replay the two Lean proofs. Check both graphs and every unordered pair."""
from pathlib import Path
from hashlib import sha256
import os
import re
import sys
import subprocess
import verify73 as v

def check_g6(rows):
    n=len(rows)
    raw=Path(f'Red{n}.g6').read_bytes()
    v.require(raw==v.graph6(rows),'graph6 differs')
    v.require(raw[0]==126 and sum((raw[k]-63)*64**(3-k) for k in (1,2,3))==n,'graph6 header')
    stream=''.join(format(c-63,'06b') for c in raw[4:-1])
    m=n*(n-1)//2
    v.require(len(stream)==m+(-m)%6 and not stream[m:].strip('0'),'graph6 padding')
    v.require(all(stream[j*(j-1)//2+i]==str(rows[j]>>i&1) for j in range(n) for i in range(j)),'graph6 edge mismatch')

def check_files():
    small,large=v.graphs(v.core())
    hs=v.audit(small,72,73)
    hl=v.audit(large,289,291)
    v.require(hs==[{70:5220,71:15660},{71:5220,72:15805}],'290 histogram')
    v.require(hl==[{286:41760,288:293770},{288:41760,290:294930}],'1160 histogram')
    text=Path('Book73.lean').read_text(encoding='utf-8')
    words=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',text)]
    seqs=v.decode(v.X+v.Y)
    expected=[sum((x==s)<<i for i,x in enumerate(row)) for row in seqs for s in (1,-1)]
    v.require(words==expected,'Lean positive and negative supports differ')
    for name in 'BCPQRDE':
        section=text.split('def '+name+' : Block := four')[1].strip().splitlines()[:2]
        digits=[int(w) for w in re.findall(r'-?\d+', ' '.join(section))]
        blocks=v.decode(getattr(v,name))
        if name=='Q':
            blocks=[[x if i%2==0 else -x for x in row] for i,row in enumerate(blocks)]
        v.require(digits==[x for row in blocks for x in row], 'block mismatch '+name)
    digits=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',Path('Book73Rows.lean').read_text(encoding='utf-8'))]
    spaced_rows=[sum(((w>>i)&1)<<(16*i) for i in range(290)) for w in small]
    v.require(digits==spaced_rows,'Lean row data differ from constructed graph')
    data=v.matrix(small)
    v.require(data==Path('Red290.txt').read_bytes(),'red adjacency data differ')
    check_g6(small)
    check_g6(large)
    v.require(sha256(data).hexdigest()=='1cd65ab23dc52e76d93d2f641a5af96b087df5dd53eb566bd39f6e5c0f489ba2','290 digest')
    v.require(sha256(v.matrix(large)).hexdigest()=='e9570ec39e4bc94e16d1040dcba79601e3e37cb3d6d1d021b831dd1700431328','1160 digest')
    print('6 ternary words, 7 small blocks, 290 Lean rows, adjacency text and both graph6 files agree.')

def run(*args):
    print(' '.join(args),flush=True)
    result=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
    print(result.stdout,flush=True)
    result.check_returncode()
    return result.stdout

if __name__=='__main__':
    os.chdir(Path(__file__).resolve().parent)
    if hasattr(sys.stdout,'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    check_files()
    if '--graph-only' in sys.argv:
        sys.exit(0)
    os.environ['LEAN_NUM_THREADS']='1'
    os.environ['LEAN_PATH']=str(Path.cwd())
    run('lake','env','lean','--version')
    for mod,goal in [('Book73','Book.value_72_73'),('Book73Rows','Book.Direct73.exact')]:
        log=run('lake','env','lean','-j1','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
        v.require(goal+' : Book.IsBookRamsey 72 73 291' in log,'missing theorem')
        v.require("'"+goal+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,'unexpected axioms')
        run('lake','env','leanchecker','-v',mod)
    print('Both proofs checked and replayed.')
