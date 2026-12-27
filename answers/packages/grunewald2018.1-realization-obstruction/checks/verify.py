#!/usr/bin/env python3
"""Independent finite checks; no Lean execution."""
import importlib.util, itertools, json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location("rec",ROOT/"recognize.py")
rec=importlib.util.module_from_spec(spec);spec.loader.exec_module(rec)

def hall_direct(triples):
    for bits in range(1,1<<len(triples)):
        family=[t for i,t in enumerate(triples) if bits>>i&1]
        if len(set().union(*(set(t) for t in family))) < len(family)+2:
            return False
    return True

def check():
    examples=[]
    for m in range(4,21):
        n,e=rec.necklace(m)
        ts,certs=rec.verify_graph(n,e)
        assert len(ts)==m and len(e)==3*m and n==2*m
        assert len(ts)+2<n
        assert not rec.recognize(n,e)[0]
        examples.append({"m":m,"vertices":n,"edges":len(e),"triangles":len(ts)})
    n,e=rec.repaired_example()
    ts,certs=rec.verify_graph(n,e)
    assert n==21 and len(e)==57 and len(ts)==19==n-2
    sub=[t for t in ts if max(t)<15]
    assert len(sub)==15 and len(set().union(*(set(t) for t in sub)))==15
    assert not rec.recognize(n,e)[0]
    families=0
    for size in range(3,7):
        allts=list(itertools.combinations(range(size),3))
        for ts0 in itertools.combinations(allts,size-2):
            expected=hall_direct(ts0)
            got=all(rec.pair_deleted_matching(size,ts0,p)[1] is None
                    for p in itertools.combinations(range(size),2))
            assert expected==got
            families+=1
    report={"status":"passed","necklace_families":examples,
            "repaired":{"vertices":n,"edges":len(e),"triangles":len(ts),
                       "obstructing_triangles":len(sub),"obstructing_union":15,
                       "deletion_connectivity_certificates":len(certs)},
            "exhaustive_hall_matching_comparisons":families,
            "lean_compiled":False}
    (ROOT/"checks"/"verification.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="necklace_families"},indent=2))

if __name__=="__main__":check()
