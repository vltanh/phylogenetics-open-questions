#!/usr/bin/env python3
"""Source/metadata and independent literal-certificate checks. Never invokes Lean."""
from pathlib import Path
import ast
from itertools import combinations
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

def strip_comments(s):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", s, flags=re.S))

def literal(text, name):
    match = re.search(r"^def " + name + r" : .*? := (.+)$", text, re.M)
    assert match, name
    return ast.literal_eval(match.group(1))

def independent_graph(n, edges, triples, cert):
    es = {tuple(sorted(e)) for e in edges}
    assert len(es) == len(edges)
    assert all(0 <= a < b < n for a,b in es)
    actual = set(t for t in combinations(range(n),3)
                 if all(tuple(e) in es for e in combinations(t,2)))
    assert actual == set(triples)
    assert set().union(*(set(t) for t in actual)) == set(range(n))
    assert all(sum(set(e) <= set(t) for t in actual)==1 for e in es)
    assert all(len(set(a)&set(b))<=1 for a,b in combinations(actual,2))
    roots, parents, ranks = cert
    assert len(roots) == len(parents) == len(ranks) == n
    for d in range(n):
        root=roots[d]
        assert 0<=root<n and root!=d and ranks[d][root]==0
        assert len(parents[d])==len(ranks[d])==n
        for a in range(n):
            if a in (d,root): continue
            p=parents[d][a]
            assert 0<=p<n and p!=d
            assert tuple(sorted((a,p))) in es
            assert ranks[d][p]<ranks[d][a]
        # Independent graph traversal, without the parent data.
        seen={root}
        while True:
            expanded=seen|{b for a,b in es if a in seen and b!=d}|{a for a,b in es if b in seen and a!=d}
            if expanded==seen:break
            seen=expanded
        assert seen==set(range(n))-{d}
    return {"vertices":n,"edges":len(es),"triangles":len(actual),"deletions_checked":n}

def main():
    proof_files=list((ROOT/"lean/TripletRealization").glob("*.lean"))
    proof_files.append(ROOT/"lean/palomar/TripletRealization/Solution.lean")
    for p in proof_files:
        code=strip_comments(p.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",code),p
    challenge=strip_comments((ROOT/"lean/palomar/TripletRealization/Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b",challenge))==12
    assert re.findall(r"^public import (.+)$",challenge,re.M)==["Mathlib"]
    subprocess.run([sys.executable,str(ROOT/"lean/scripts/sync_challenge_defs.py"),"--check"],check=True)
    data=(ROOT/"lean/TripletRealization/GraphData.lean").read_text()
    facts=[]
    for n in (8,21):
        edges=literal(data,f"edges{n}")
        triples=literal(data,f"triangles{n}")
        pattern=r"def certificate"+str(n)+r".*?certificateOfLists.*?\n    (\[.*\])\n    (\[.*\])\n    (\[.*\])"
        m=re.search(pattern,data,re.S)
        # Use line-bounded matching to avoid consuming the second graph.
        pattern=r"def certificate"+str(n)+r"[^\n]*\n  [^\n]*\n    (\[[^\n]*\])\n    (\[[^\n]*\])\n    (\[[^\n]*\])"
        m=re.search(pattern,data)
        assert m,n
        cert=[ast.literal_eval(m.group(i)) for i in (1,2,3)]
        facts.append(independent_graph(n,edges,triples,cert))
    bad=literal(data,"obstruction21")
    assert len(bad)==15 and len(set().union(*(set(t) for t in bad)))==15
    assert set(bad)<=set(literal(data,"triangles21"))
    import yaml
    import jsonschema
    metadata=yaml.safe_load((ROOT/"lean/palomar/TripletRealization/formalization.yaml").read_text())
    schema=json.loads((ROOT/"checks/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    report={"status":"passed","independent_literal_graph_checks":facts,
            "hall_witness":{"triangles":15,"vertices":15},
            "palomar_targets":12,"proof_source_placeholders":0,
            "custom_axiom_declarations":0,"metadata_schema":"v0.4",
            "lean_compiled":False,"kernel_checked":False,
            "comparator_run":False,"nanoda_run":False}
    (ROOT/"checks/source-verification.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__":main()
