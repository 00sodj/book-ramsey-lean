"""Rebuild each proof in a fresh directory and replay the Lean kernel."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import verify652

D=Path(__file__).resolve().parent
targets={
    "Symmetric652":"Book.Symmetric.order_652",
    "Ordinary652":"Book.KTwo.Offset.value_163_164",
    "Rows652":"Book.Rows652.order_652",
}

def require(ok, what):
    if not ok:
        raise RuntimeError(what)

def run(cmd,env):
    print(' '.join(cmd),flush=True)
    p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     encoding='utf-8',cwd=D)
    print(p.stdout,end='',flush=True)
    p.check_returncode()
    return p.stdout

def metadata():
    for line in (D/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        h,f=line.split('  ',1)
        require(hashlib.sha256((D/f).read_bytes()).hexdigest()==h, 'SHA-256 mismatch for '+f)
    print('File digests verified.')

def main():
    if hasattr(sys.stdout,'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    metadata()
    verify652.main()
    if '--data-only' in sys.argv:
        return
    flags=set(sys.argv[1:])
    require(flags <= {'--structural','--direct'} and len(flags)<=1, 'Use --structural or --direct, or neither.')
    env=dict(os.environ, LEAN_NUM_THREADS='1')
    env.pop('LEAN_PATH',None)
    require('4.36.0' in run(['lake','env','lean','--version'],env), 'Unexpected Lean version')
    paths=run(['lake','env',sys.executable,'-c','import os; print("PATHS="+os.environ["LEAN_PATH"])'],env)
    lean_path=next(x[6:] for x in paths.splitlines() if x.startswith('PATHS='))
    bindir=Path(run(['lake','env','lean','--print-prefix'],env).strip().splitlines()[-1])/'bin'
    env['PATH']=str(bindir)+os.pathsep+env.get('PATH','')
    suffix='.exe' if os.name=='nt' else ''
    with tempfile.TemporaryDirectory(prefix='audit_',dir=D) as tmp:
        env['LEAN_PATH']=tmp+os.pathsep+lean_path
        for mod,target in targets.items():
            if '--structural' in flags and mod=='Rows652':
                continue
            if '--direct' in flags and mod!='Rows652':
                continue
            log=run([str(bindir/('lean'+suffix)),'-j1','-DwarningAsError=true','-o',str(Path(tmp)/(mod+'.olean')),mod+'.lean'],env)
            require(target+' :' in log,'Missing theorem '+target)
            require("'"+target+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                    'Unexpected axioms for '+target)
            replay=run([str(bindir/('leanchecker'+suffix)),'-v',mod],env)
            require('replaying '+mod in replay,'Missing replay for '+mod)
    print('All selected Lean proofs passed and were replayed.')

if __name__=='__main__':
    main()
