"""Recheck the two Lean proofs and cross-check all graph representations."""
from pathlib import Path
from hashlib import sha256
import os
import re
import sys
import subprocess
import verify81 as v

def check_files():
    rows=v.make_graph()
    v.verify(rows)
    words=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+', Path('Book81.lean').read_text(encoding='utf-8'))]
    v.require(words==[v.A,v.C,v.D], 'the three construction inputs differ')
    digits=[int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+', Path('Book81Rows.lean').read_text(encoding='utf-8'))]
    v.require(digits==rows, 'Lean row data differ from constructed graph')
    data=v.matrix(rows)
    v.require(data==Path('Red322.txt').read_bytes(),'red adjacency data differ')
    raw=Path('Red322.g6').read_bytes()
    v.require(raw==v.graph6(rows),'graph6 differs')
    # Decode graph6 in increasing column order without using the exporter.
    v.require(raw[0]==126 and sum((raw[k]-63)*64**(3-k) for k in (1,2,3))==322,'graph6 header')
    stream=''.join(format(c-63,'06b') for c in raw[4:-1])
    v.require(len(stream)==51684 and stream[51681:]=='000','graph6 padding')
    v.require(all(stream[j*(j-1)//2+i]==str(rows[j]>>i&1) for j in range(322) for i in range(j)),'graph6 edge mismatch')
    v.require(sha256(data).hexdigest()=='8639d5a2a8898b86ae8a788fb97c392255353cdad84df855513def32a85a3c00','unexpected matrix digest')
    print('All three words, 322 Lean rows, adjacency text and graph6 agree.')
    print('Adjacency SHA-256',sha256(data).hexdigest())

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
    for mod,goal in [('Book81','Book.value_80_81'),('Book81Rows','Book.Direct81.exact')]:
        log=run('lake','env','lean','-j1','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean')
        v.require(goal+' : Book.IsBookRamsey 80 81 323' in log,'missing theorem')
        v.require("'"+goal+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,'unexpected axioms')
        run('lake','env','leanchecker','-v',mod)
    print('Both proofs checked and replayed.')

