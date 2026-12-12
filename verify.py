#!/usr/bin/env python3
"""Compile T4Complete from source against pinned prerequisites and audit the result."""
import argparse, datetime, hashlib, json, os, re, shutil, subprocess, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
TOOLCHAIN = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def verify():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base',type=Path,required=True,help='Prepared directory containing runtime/ and integration/')
    ap.add_argument('--output',type=Path,required=True,help='New folder for logs and oleans')
    ap.add_argument('--jobs',type=int,default=4)
    ap.add_argument('--replay',action='store_true',help='Also run leanchecker on T4Complete')
    args=ap.parse_args()
    base=args.base.resolve()
    bins=(base/'runtime/lean-4.35.0-linux/bin').resolve()
    project=base/'integration'
    mathlib=base/'runtime/mathlib4'
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    env=os.environ.copy()
    env['PATH']=str(bins)+os.pathsep+env['PATH']
    for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT']:
        env.pop(k,None)
    ver=subprocess.check_output([bins/'lean','--version'],env=env,text=True).strip()
    if TOOLCHAIN not in ver: raise RuntimeError(ver)
    msha=sha(mathlib/'lake-manifest.json')
    if msha!='6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147': raise RuntimeError("Wrong mathlib manifest")
    leanpath=subprocess.check_output([bins/'lake','env','printenv','LEAN_PATH'],
        cwd=project,env=env,text=True).strip()
    env['LEAN_PATH']=str(out)+os.pathsep+leanpath
    result={'lean':ver,'mathlib_pin':MATHLIB,'mathlib_manifest_sha256':msha,
       'base_modules':'precompiled, source and SHA-256 inventory provided separately',
       'runs':[]}
    def record():
        (out/'receipt.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    def run(name,cmd):
        t=time.monotonic()
        start=datetime.datetime.now(datetime.timezone.utc).isoformat()
        with (out/(name+'.log')).open('w') as log:
            r=subprocess.run(cmd,cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT,text=True)
        result['runs'].append(dict(name=name,code=r.returncode,start_utc=start,
            elapsed_s=round(time.monotonic()-t,2),argv=[str(c) for c in cmd],
            log_sha256=sha(out/(name+'.log'))))
        record()
        print(name,'exit',r.returncode,flush=True)
        if r.returncode:raise RuntimeError('See '+str(out/(name+'.log')))
    for name in ['T4Complete','T4Audit']:
        f=out/(name+'.lean')
        shutil.copyfile(HERE/f.name,f)
        result[name+'_source_sha256']=sha(f)
        run(name,[bins/'lean','-j'+str(args.jobs),'--root=.',
            '-DautoImplicit=false','-DwarningAsError=true','-DmaxRecDepth=4000',
            '-o',name+'.olean',f.name])
        result[name+'_olean_sha256']=sha(out/(name+'.olean'))
        record()
    audit=(out/'T4Audit.log').read_text()
    requests=re.findall(r'^#print axioms (\S+)',(out/'T4Audit.lean').read_text(),re.M)
    entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",audit)
    axioms={name:[x.strip() for x in a.split(',') if x.strip()] for name,a in entries}
    if set(axioms)!=set(requests) or len(requests)<20: raise RuntimeError('Incomplete axiom list')
    allowed={'propext','Classical.choice','Quot.sound'}
    if any(set(v)-allowed for v in axioms.values()): raise RuntimeError(str(axioms))
    result['axioms']=axioms
    record()
    if args.replay:
        env['LEAN_NUM_THREADS']='2'
        run('kernel_replay',[bins/'leanchecker','--verbose','T4Complete'])
    result['result']='PASS'
    record()
    print('PASS',len(requests),'axiom checks')
if __name__=='__main__': verify()
