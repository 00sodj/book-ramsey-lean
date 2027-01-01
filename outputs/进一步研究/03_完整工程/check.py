"""Rebuild from Lean sources in a clean temporary directory and replay every module."""
import os
import re
import sys
import json
import argparse
import subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
REV='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
ALLOWED={'propext','Classical.choice','Quot.sound'}

def require(condition,message):
    if not condition:
        raise RuntimeError(message)

def read(path):
    return path.read_text(encoding='utf-8-sig')

def sha(path):
    return sha256(path.read_bytes()).hexdigest()

def verify_digest(folder):
    entries=read(folder/'SHA256SUMS.txt').splitlines()
    for row in entries:
        expected,name=row.split('  ',1)
        require(sha(folder/name)==expected,'Digest mismatch for '+name)
    print('SHA-256 matches for',len(entries),'files in',folder.name,flush=True)

def order():
    names=read(HERE/'order.txt').split()
    require(names and len(names)==len(set(names)) and names[0]=='BookRamsey' and names[-1]=='BookFurther','Module list')
    require(set(names)=={x.stem for x in HERE.glob('Book*.lean')},'Files differ from module list')
    require(read(HERE/'lean-toolchain').strip()=='leanprover/lean4:v4.36.0','Toolchain mismatch')
    deps=json.loads(read(HERE/'lake-manifest.json'))['packages']
    require([d['rev'] for d in deps if d['name']=='mathlib']==[REV],'Mathlib mismatch')
    seen=set()
    for name in names:
        require(re.fullmatch(r'Book\w+',name),'Invalid module')
        text=read(HERE/(name+'.lean'))
        imports=set(re.findall(r'^import (Book\S+)',text,re.M))
        require(imports<=seen,'Import order of '+name)
        if name=='BookFurther':
            require(imports==seen,'Missing source from final audit')
        seen.add(name)
    return names

def audit(name,log):
    src=read(HERE/(name+'.lean'))
    expected=re.findall(r'^#print axioms (\S+)',src,re.M)
    found=re.findall(r"^'(\S+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)\r?$",log,re.M)
    require([n for n,_ in found]==expected,'Missing or out-of-order axioms for '+name)
    if name in ('BookRamsey','BookFurther'):
        require(len(set(expected))==len(expected) and len(expected)>0,'Duplicate or empty checks in '+name)
        require(expected==re.findall(r'^#check (\S+)',src,re.M),'Signature and axiom lists differ')
        for n in expected:
            require(re.search('^'+re.escape(n)+r'(?:\s|\.|\{)',log,re.M),'Missing signature '+n)
    for n,axioms in found:
        require(axioms=='' or set(axioms.split(', '))<=ALLOWED,'Unexpected axiom for '+n)
    for needle in ('sorryAx','error:','warning:','[kernel]','PANIC'):
        require(needle not in log,'Unexpected diagnostic '+needle)
    return found

def replay(name,log):
    require(log.strip()=='replaying '+name,'Unexpected replay result for '+name)

def summary(names,items):
    print(len(names),'modules checked and replayed,',len(items),'axiom reports for',
          len({n for n,_ in items}),'distinct declarations.')
    for keys,total in Counter(s for _,s in items).most_common():
        print(' ',total,'  [',keys,']')
    print('No axioms outside the allowed set.',flush=True)

def run(args,env=None):
    print(' '.join(map(str,args)),flush=True)
    p=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
    if p.returncode:
        print(p.stdout,flush=True)
        p.check_returncode()
    return p.stdout

def faster_pairs(text):
    """Same statements and words, proving two finite checks by multiplier orbits."""
    for n,m,g in [(146,290,49),(134,266,9)]:
        key=f'Pair.of_words {n} {m}\n'
        if key not in text:continue
        start=text.index(key)
        tail='(by decide +kernel) (by decide) (by decide)'
        rep=text.index(tail,start)
        # Keep the smallest nonzero representative of each orbit.
        seen=set()
        keep=0
        for i in range(1,m):
            if i in seen:continue
            keep+=1<<i
            j=i
            while j not in seen:
                seen.add(j)
                j=j*g%m
            require(j==i,'Not a unit action')
        h=pow(g,-1,m)
        k=1
        while pow(g,k,m)!=1:k+=1
        replacement=f"""(by
      refine ⟨by decide +kernel,by decide +kernel,?_⟩
      apply Book.Double.by_orbits (G := Fin {m}) {g} {h} (by decide +kernel)
        (fun x => Nat.testBit {hex(keep)} x.val) {k-1} <;> decide +kernel)
    (by decide) (by decide)"""
        text=text[:rep]+replacement+text[rep+len(tail):]
    return text

def split_foundation(folder):
    """Split at closed namespaces. Two large proof terms use the orbit lemma."""
    file=HERE/'BookRamsey.lean'
    require(sha(file)=='dc106c8c22982d6049c0f0bf0a5dbb58592632dbcc25833cf07543f851a6884d','Base SHA')
    original=read(file)
    lines=original.splitlines(keepends=True)
    cuts=[1197,2149,3224,4078,5152,6354,7417,8482,9602,10703,11651,12516,
          13662,14468,14934,14960,14974,15004,15150,15459,15551,16226,16974,17572,len(lines)]
    files={}
    raw=[]
    start=0
    prefix=''
    for i,stop in enumerate(cuts):
        name='BookRamsey' if stop==len(lines) else f'Foundation{i+1:02d}'
        if stop!=len(lines):
            require(lines[stop-1].startswith('end Book'),'Bad split boundary')
        body=''.join(lines[start:stop])
        raw.append(body)
        target=Path(folder)/(name+'.lean')
        segment=faster_pairs(body)
        if segment!=body:segment='open Fin.CommRing\n'+segment
        target.write_bytes((prefix+segment).encode('utf-8'))
        files[name]=target
        prefix='import '+name+'\n'
        start=stop
    require(''.join(raw)==original,'Unexpected missing text')
    return files

def fresh(names,save,split=False):
    items=[]
    env=dict(os.environ,LEAN_NUM_THREADS='1')
    env.pop('LEAN_PATH',None)
    version=run(['lake','env','lean','--version'],env)
    require('version 4.36.0,' in version,version)
    print(version.strip(),flush=True)
    # Lake provides the pinned dependencies. The temporary output takes precedence
    # over any old olean file from an earlier build of this project.
    lake_paths=run(['lake','env',sys.executable,'-c','import os; print("PATHS="+os.environ["LEAN_PATH"])'],env)
    paths=next(s[6:] for s in lake_paths.splitlines() if s.startswith('PATHS='))
    if save:
        save.mkdir(exist_ok=True,parents=True)
    with TemporaryDirectory(prefix='rebuild_',dir=HERE) as folder:
        env['LEAN_PATH']=str(folder)+os.pathsep+paths
        prefix=run(['lake','env','lean','--print-prefix'],env).strip().splitlines()[-1]
        bindir=Path(prefix)/'bin'
        suffix='.exe' if os.name=='nt' else ''
        env['PATH']=str(bindir)+os.pathsep+env['PATH']
        parts=split_foundation(folder) if split else {}
        steps=[*parts,*names[1:]] if split else names
        for name in steps:
            target=Path(folder)/(name+'.olean')
            root=['-R',folder] if name in parts else []
            out=run([bindir/('lean'+suffix),'-j1','-DwarningAsError=true',*root,'-o',target,parts.get(name,name+'.lean')],env)
            if name in names:
                rows=audit(name,out)
            else:
                require(not out.strip(),'Unexpected output in '+name)
                rows=[]
            items.extend(rows)
            rep=run([bindir/('leanchecker'+suffix),'-v',name],env)
            replay(name,rep)
            if save:
                (save/(name+'.txt')).write_text(out,encoding='utf-8')
                (save/(name+'-replay.txt')).write_text(rep,encoding='utf-8')
    summary(steps,items)

def records(names,path):
    verify_digest(path)
    items=[]
    record=json.loads(read(path/'modules.json'))
    require(list(record)==names,'Module list of records differs')
    for name in names:
        line=record[name]
        require(line['sha256']==sha(HERE/(name+'.lean')),'Source differs for '+name)
        require(line['lean']==line['leanchecker']==0,'Nonzero exit for '+name)
        log=read(path/line['output']) if line['output'] else ''
        rows=audit(name,log)
        require(line['axiom_reports']==len(rows),'Unexpected axiom report count')
        items.extend(rows)
        replay(name,line['replay'])
    print('Saved records only. No Lean execution in this mode.')
    summary(names,items)

if __name__=='__main__':
    if hasattr(sys.stdout,'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--records',action='store_true',help='Only check stored logs and hashes, without invoking Lean')
    parser.add_argument('--split',action='store_true',help='Split the base and prove the 146 and 134 checks via orbits to limit peak memory')
    parser.add_argument('--save',type=Path,help='Save fresh Lean stdout and replay logs to a separate folder')
    options=parser.parse_args()
    os.chdir(HERE)
    verify_digest(HERE)
    names=order()
    if options.records:
        records(names,HERE.parent/'04_核验记录')
    else:
        fresh(names,options.save,options.split)
