"""Verify the inductive shape frontier and all avoidance witnesses; optionally replay both independent proofs."""
from pathlib import Path
from itertools import combinations
import argparse,gzip,hashlib,json,re,subprocess,tempfile
from trees import hosts,remove,shape,profile,dimacs

def lean_hosts(root):
    """Read the literal Shape values used by profileOf in the Lean project."""
    src=(root.parent/'lean'/'UniversalFive'/'Defs.lean').read_text()
    block=src.split('def minimalFive : List Shape :=',1)[1].split('def geneGuarantee',1)[0].strip()
    row=r'⟨([0-9]+),\s*\[([0-9]+(?:,\s*[0-9]+)*)\]⟩'
    assert re.fullmatch(r'\[\s*'+row+r'(?:,\s*'+row+r')*\s*\]',block)
    for n,values in re.findall(row,block):
        yield int(n),[int(m) for m in values.split(',')]


def check_cuts(n,cuts,host):
    """Compare every resolution on the same labelled quartet as the distance test."""
    assert len(set(cuts))==len(cuts)==n-3
    assert all(0<m<2**n and 2<=m.bit_count()<=n-2 for m in cuts)
    for (a,b,c,d),partner in host.items():
        resolved=set()
        for m in cuts:
            bits=[(m>>i)&1 for i in (a,b,c,d)]
            if sum(bits)==2:
                resolved.add(bits[1:].index(bits[0]))
        assert resolved=={partner},(n,a,b,c,d)


def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--enumerator',type=Path)
    arg.add_argument('--drat-trim',type=Path)
    arg.add_argument('--scratch',type=Path)
    args=arg.parse_args()
    if args.drat_trim and not args.scratch:arg.error('--drat-trim requires --scratch on a disk-backed filesystem')
    if args.scratch:args.scratch.mkdir(parents=True,exist_ok=True)
    root=Path(__file__).parent
    cases=json.loads((root/'cases.json').read_text())
    assert all(10<=r['n']<=13 for r in cases)
    assert len(cases)==len({(r['n'],r['index']) for r in cases})
    masks=lean_hosts(root)
    hashes={(int(a),int(b)):digest for a,b,_,_,_,digest in
             (row.split() for row in (root/'proof-receipts.txt').read_text().splitlines())}
    assert set(hashes)=={(r['n'],r['index']) for r in cases if r['opponent'] is None}
    old=None;allnodes=0;inputs=[];expected=[]
    for n in range(10,14):
        group=[r for r in cases if r['n']==n]
        allshapes=hosts(n)
        candidates={shape(t) for t in allshapes if old is None or
                    all(shape(remove(t,x)) in old for x in range(n))}
        assert candidates=={r['shape'] for r in group} and len(candidates)==len(group)
        bad=set()
        for r in group:
            t=tuple(map(tuple,r['host']))
            assert shape(t)==r['shape']
            host=profile(t,n);opp=r['opponent']
            if opp is not None:
                other=profile(opp,n)
                assert all(any(host[q]!=other[q] for q in combinations(y,4)) for y in combinations(range(n),5))
                bad.add(r['shape'])
            else:
                leaves,cuts=next(masks)
                assert leaves==n
                check_cuts(n,cuts,host)
                cnf=dimacs(n,5,t).encode()
                assert hashlib.sha256(cnf).hexdigest()==hashes[n,r['index']]
                if args.drat_trim:
                    with tempfile.TemporaryDirectory(dir=args.scratch) as wd:
                        wd=Path(wd);f=wd/'host.cnf';f.write_bytes(cnf)
                        g=wd/'host.drat';g.write_bytes(gzip.decompress((root/'proofs'/f"{n}-{r['index']}.drat.gz").read_bytes()))
                        run=subprocess.run([str(args.drat_trim.resolve()),str(f),str(g)],capture_output=True,check=True)
                        assert b's VERIFIED' in run.stdout
            ids={v:-(i+1) for i,v in enumerate(sorted({v for e in t for v in e if v<0}))}
            inputs.append(' '.join(map(str,[n]+[ids.get(v,v) for e in t for v in e])))
            expected.append(('avoid' if opp is not None else 'universal',r['search_nodes']))
            allnodes+=r['search_nodes']
        print(n,'shapes',len(allshapes),'frontier',len(group),'bad',len(bad),'minimal universal',len(group)-len(bad))
        if n==10:assert bad==candidates
        if n==12:assert bad
        old=bad
    assert not old and next(masks,None) is None
    if args.enumerator:
        run=subprocess.run([str(args.enumerator.resolve())],input='\n'.join(inputs)+'\n',
                           capture_output=True,text=True,check=True)
        got=[(t[0],int(t[1])) for t in map(str.split,run.stdout.splitlines())]
        assert got==expected
        for r,line in zip(cases,run.stdout.splitlines()):
            n=r['n']
            tail=[x if x<n else n-1-x for x in map(int,line.split()[2:])]
            if r['opponent'] is None:
                assert not tail
                continue
            assert len(tail)==2*(2*n-3)
            other=profile(list(zip(tail[::2],tail[1::2])),n)
            host=profile(r['host'],n)
            assert all(any(host[q]!=other[q] for q in combinations(y,4)) for y in combinations(range(n),5))
    print('cases',len(cases),'independent search nodes',allnodes,'UNSAT certificates',len(hashes))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    main()
