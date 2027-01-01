"""Replay the two Lean proofs. Check both graphs and every unordered pair."""
from pathlib import Path
from hashlib import sha256
import os
import re
import sys
import subprocess
import verify151 as v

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
    hs=v.audit(small,150,151)
    hl=v.audit(large,601,603)
    v.require(hs==[{148:22575,149:67725},{149:22575,150:68026}],'602 histogram')
    v.require(hl==[{598:180600,600:1267210},{600:180600,602:1269618}],'2408 histogram')
    text=Path('Book151.lean').read_text(encoding='utf-8')
    words=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',text)]
    spaced=[sum(((w>>i)&1)<<(8*i) for i in range(19)) for w in v.SEED]
    v.require(words==spaced,'skew seeds differ')
    for name in 'BCPQRDE':
        section=text.split('def '+name+' : Block := four')[1].strip().splitlines()[:2]
        digits=[int(w) for w in re.findall(r'-?\d+', ' '.join(section))]
        v.require(digits==[x for row in getattr(v,name) for x in row], 'block mismatch '+name)
    digits=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',Path('Book151Rows.lean').read_text(encoding='utf-8'))]
    spaced_rows=[sum(((w>>i)&1)<<(16*i) for i in range(602)) for w in small]
    v.require(digits==spaced_rows,'Lean row data differ from constructed graph')
    data=v.matrix(small)
    v.require(data==Path('Red602.txt').read_bytes(),'red adjacency data differ')
    check_g6(small)
    check_g6(large)
    v.require(sha256(data).hexdigest()=='467f46b981f3f5d6d078aa94be8a121e488018ff85fbb5d56db6b10de70887ba','602 digest')
    v.require(sha256(v.matrix(large)).hexdigest()=='effb2542a5bd8e6cdbc9dd4e577919f2ccb93ca16c891927914105ab2b8fec43','2408 digest')
    print('16 skew seeds, 7 small blocks, 602 Lean rows, adjacency text and both graph6 files agree.')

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
    for mod,goal in [('Book151','Book.value_150_151'),('Book151Rows','Book.Direct151.exact')]:
        log=run('lake','env','lean','-j1','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
        v.require(goal+' : Book.IsBookRamsey 150 151 603' in log,'missing theorem')
        v.require("'"+goal+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,'unexpected axioms')
        run('lake','env','leanchecker','-v',mod)
    print('Both proofs checked and replayed.')
