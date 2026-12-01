#!/usr/bin/env python3
"""Literal graphs, primitive CFI-model agreement, exact isomorphism and source checks.
No Lean executable, elaborator, kernel, or native_decide is run by this script.
"""
from pathlib import Path
from itertools import product
import argparse,ast,json,re,subprocess,sys
from exact_graphs import adjacency,ordered_edge,components,delete_leaf,isomorphic,build
ROOT=Path(__file__).resolve().parents[1]

def local_edges(l,r,c):
    return [(0,4),(1,4),(2,3) if l else (2,5),(4,5) if l else (3,5),
      (1,6) if c else (0,6),(2,6) if c else (3,6),
      ((0,3) if c else (1,2)) if r else ((0,7) if c else (1,7)),
      (6,7) if r else ((3,7) if c else (2,7)),(0,8),(2,8),(1,3),(8,9)]

def literal(n,twist):
    edges=[]
    for v in range(n):
        edges.extend(ordered_edge((v,a),(v,b)) for a,b in local_edges(v==0,v==n-1,twist and v==n-1))
    edges.extend(ordered_edge((v,a),(v+1,b)) for v in range(n-1) for a,b in [(6,4),(7,5)])
    assert len(edges)==len(set(edges))
    return tuple(sorted(edges,key=repr))

def labels(n):
    return {(v,9):('Y',v) for v in range(n)}|{(0,5):('A',),(n-1,7):('B',)}

def perm_slot(a,b,z,s):
    middle=lambda a,z:2*a+z
    return [middle(a,z),middle(a,1-z),middle(1-a,z),middle(1-a,1-z),
      5 if a else 4,4 if a else 5,7 if b else 6,6 if b else 7,9 if z else 8,8 if z else 9][s]

def card_map(n,x,node):
    v,s=node
    if x[0]=='Y':a=int(x[1]<v);z=int(x[1]==v)
    else:a=int(x[0]=='A');z=0
    b=a^z^int(v==n-1)
    return v,perm_slot(a,b,z,s)

def primitive_agreement(n,twist,edges):
    tree={v:[v-1 if v else ('x','A'),v+1 if v+1<n else ('x','B'),('x',v)] for v in range(n)}
    charges={n-1:1} if twist else {}
    def image(node):
        v,s=node;c=int(twist and v==n-1)
        if s<4:
            a,z=divmod(s,2)
            return ('m',v,(a,a^z^c,z))
        if s==9:return ('x',v)
        if s==5 and v==0:return ('x','A')
        if s==7 and v==n-1:return ('x','B')
        return ('p',v,(s-4)//2,(s-4)%2)
    assert {ordered_edge(image(a),image(b)) for a,b in edges}==set(build(tree,charges))

def family_check(r):
    n=r-2;lab=labels(n);a=literal(n,False);b=literal(n,True)
    for twist,edges in [(False,a),(True,b)]:
        primitive_agreement(n,twist,edges)
        graph=adjacency(edges)
        assert len(graph)==10*r-20 and len(edges)==14*r-30
        assert all(len(ns)==(1 if u in lab else 3) for u,ns in graph.items())
        assert len(components(graph,edges))==1
        bridges=[e for e in edges if len(components(graph,[f for f in edges if f!=e]))>1]
        assert len(bridges)==r and all(any(u in lab for u in e) for e in bridges)
    assert isomorphic(a,a,lab,lab), 'positive control'
    assert not isomorphic(a,b,lab,lab)
    for leaf,x in lab.items():
        da,db=delete_leaf(a,leaf),delete_leaf(b,leaf)
        la={u:y for u,y in lab.items() if u!=leaf}
        f=lambda u:card_map(n,x,u)
        assert {f(u) for u in adjacency(da)}==set(adjacency(db))
        assert {ordered_edge(f(u),f(v)) for u,v in da}==set(db)
        assert all(f(u)==u for u in la)
        assert all(f(f(u))==u for u in adjacency(da))
        assert isomorphic(da,db,la,la)
    return dict(leaves=r,vertices=len(adjacency(a)),edges=len(a),excess=len(a)-len(adjacency(a)),
      nonisomorphic=True,exact_card_isomorphisms=r,explicit_card_maps=r,
      independently_constructed_hosts=2,only_pendant_bridges=True)

def local_check():
    cases=0
    erased=[set(),{4,5},{6,7},{8,9}];parents=[0,4,6,8]
    for l,r,c,d,k,a,b,z in product(range(2),range(2),range(2),range(2),range(4),range(2),range(2),range(2)):
        valid=d==c^a^b^z and (k!=1 or l) and (k!=2 or r) and (not l or k==1 or not a) and (not r or k==2 or not b) and (k==3 or not z)
        if not valid:continue
        def adj(c,u,v):return ordered_edge(u,v) in {ordered_edge(*e) for e in local_edges(l,r,c)}
        def card(c,u,v):
            return u!=v and u not in erased[k] and v not in erased[k] and (adj(c,u,v) or(k!=0 and adj(c,u,parents[k]) and adj(c,parents[k],v)))
        for u,v in product(range(10),repeat=2):
            assert card(c,u,v)==card(d,perm_slot(a,b,z,u),perm_slot(a,b,z,v))
        cases+=1
    return cases

def path_certificate_check():
    text=(ROOT/'lean/LinearCFI/Paths.lean').read_text()
    tables={}
    for name in ('anchorTail','alternateTail'):
        part=text.split('def '+name,1)[1].split('\ntheorem',1)[0].split('\ndef ',1)[0]
        for l,r,c,row in re.findall(r'\| (false|true), (false|true), (false|true) => !(\[.*\])',part):
            tables[name,tuple(v=='true' for v in (l,r,c))]=ast.literal_eval(row)
    assert len(tables)==16
    anchors=bypasses=degrees=0
    for flags in product((False,True),repeat=3):
        l,r,c=flags;es=local_edges(*flags);edge_set={ordered_edge(*e) for e in es}
        leaf=lambda s:s==9 or (l and s==5) or (r and s==7)
        for s,tail in enumerate(tables['anchorTail',flags]):
            if s:
                path=[s]+tail+[0]
                assert all(ordered_edge(a,b) in edge_set for a,b in zip(path,path[1:]));anchors+=1
            d=sum(s in e for e in es)+int((not l and s in (4,5)) or (not r and s in (6,7)))
            assert d==(1 if leaf(s) else 3);degrees+=1
        for i,tail in enumerate(tables['alternateTail',flags]):
            u,v=es[i]
            if leaf(u) or leaf(v):continue
            path=[u]+tail+[v];allowed=edge_set-{ordered_edge(u,v)}
            assert all(ordered_edge(a,b) in allowed for a,b in zip(path,path[1:]));bypasses+=1
    return dict(anchor_paths=anchors,local_edge_bypasses=bypasses,local_degree_tables=degrees)

def strip_comments(text):
    out=[];i=depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0
    return ''.join(out)

def source_check():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_targets.py'),'--check'],check=True,stdout=sys.stderr)
    files=list((ROOT/'lean/LinearCFI').glob('*.lean'))+[ROOT/'lean/palomar/LinearCFI/Solution.lean']
    for p in files:
        text=strip_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text),p
        assert text.rstrip().endswith('end LinearCFI') or text.rstrip().endswith('end LinearCFIChallenge'),p
    ch=strip_comments((ROOT/'lean/palomar/LinearCFI/Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b',ch))==15
    assert re.findall(r'^import (.+)$',ch,re.M)==['Mathlib']
    cfg=json.loads((ROOT/'lean/palomar/LinearCFI/comparator.json').read_text())
    assert len(cfg['theorem_names'])==15
    assert cfg['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    return dict(library_modules=len(files)-1,exact_targets=15,library_or_solution_holes=0,challenge_holes=15,scope='source inspection and independent finite checks')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source-only',action='store_true');a=ap.parse_args()
    result={'source':source_check()}
    if not a.source_only:
        result['local_switch_cases']=local_check()
        result['path_certificates']=path_certificate_check()
        result['families']=[family_check(r) for r in range(4,9)]
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
