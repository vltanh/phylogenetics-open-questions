#!/usr/bin/env python3
"""Deterministically regenerate the finite profiles and pruning certificates."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from trees import data
ROOT=Path(__file__).resolve().parents[1]
s5,b5,t5,v5lex=data(5)
s6,b6,t6,v6=data(6)
# Five columns are indexed by the omitted label, as in the paper/Lean definitions.
col5=[s5.index(tuple(x for x in range(5) if x!=i)) for i in range(5)]
v5=[tuple(v[i] for i in col5) for v in v5lex]
v5=sorted(v5)
v6=[tuple(v) for v in v6]
idx6=[[s6.index(tuple(x for x in range(6) if x not in (a,b))) for b in range(6) if b!=a] for a in range(6)]

def certificate(rows,domain,constraints):
    nodes=[];memo={};counts=Counter()
    bits=[[sum(1<<r for r,v in enumerate(rows) if v[i]==x) for x in range(3)] for i in range(len(rows[0]))]
    containing={i:[j for j,C in enumerate(constraints) if i in C] for i in domain}
    def go(ctx,candidates):
        key=tuple(sorted(ctx.items()))
        if key in memo:return memo[key]
        if len(ctx)==len(domain):
            good=next((r for r,v in enumerate(rows) if all(v[i]==x for i,x in ctx.items())),None)
            if good is not None:
                node=('leaf',good);counts['leaf']+=1
                nodes.append(node);memo[key]=len(nodes)-1;return memo[key]
        for ci,cand in enumerate(candidates):
            if not cand:
                node=('bad',ci);counts['bad']+=1
                nodes.append(node);memo[key]=len(nodes)-1;return memo[key]
        free=[i for i in domain if i not in ctx]
        if not free:raise RuntimeError('incomplete constraint set')
        def rank(i):
            viable=sum(all(candidates[j]&bits[i][x] for j in containing[i]) for x in range(3))
            return (viable,-sum(sum(j in ctx for j in constraints[z])==len(constraints[z])-1 for z in containing[i]),i)
        i=min(free,key=rank);sons=[]
        for x in range(3):
            dc=dict(ctx);dc[i]=x;nc=list(candidates)
            for ci in containing[i]:nc[ci]&=bits[i][x]
            sons.append(go(dc,nc))
        node=('split',i,*sons);counts['split']+=1
        nodes.append(node);memo[key]=len(nodes)-1;return memo[key]
    root=go({},[(1<<len(rows))-1]*len(constraints))
    return {'nodes':nodes,'root':root,'counts':dict(counts),'domain':domain,'constraints':constraints}

def vfun(values):return '!['+','.join(map(str,values))+']'
def fset(values):return '{'+','.join(map(str,values))+'}'

def make_data():
    s='''module\npublic import Mathlib\n\n@[expose] public section\nnamespace LinearQuartets\nopen Finset\nset_option autoImplicit false\n\n/-- Increasing order records each four-taxon set exactly once. -/\nabbrev Cell (n : ℕ) := Fin 4 ↪o Fin n\nabbrev Scope (k n : ℕ) := Fin k ↪o Fin n\nabbrev System (n : ℕ) := Cell n → Fin 3\nabbrev PartialSystem (n : ℕ) := Cell n → Option (Fin 3)\nabbrev Word := Fin 5 → Fin 3\n\ndef taxa {k n : ℕ} (e : Scope k n) : Finset (Fin n) := univ.map e.toEmbedding\ndef cell5 (i : Fin 5) : Cell 5 := i.succAboveOrderEmb\ndef pull {k n : ℕ} (Q : System n) (e : Scope k n) : System k := fun c => Q (c.trans e)\ndef partialPull {k n : ℕ} (P : PartialSystem n) (e : Scope k n) : PartialSystem k := fun c => P (c.trans e)\ndef row {n : ℕ} (Q : System n) (e : Scope 5 n) : Word := fun i => Q ((cell5 i).trans e)\n\n/-- The fifteen literal binary five-taxon profiles. Digit 0,1,2 identifies the\npartner of the smallest taxon in its increasing four-taxon order. -/\ndef fiveRows : Fin 15 → Word :=\n  !['''+ ',\n    '.join(vfun(v) for v in v5)+''']\n\ndef TreeLike {n : ℕ} (Q : System n) : Prop :=\n  ∀ e : Scope 5 n, ∃ r : Fin 15, row Q e = fiveRows r\n\ndef Extends {n : ℕ} (Q : System n) (P : PartialSystem n) : Prop :=\n  ∀ c v, P c = some v → Q c = v\n\ndef ThreeCompatible {n : ℕ} (P : PartialSystem n) : Prop :=\n  ∀ a b c x y z, P a = some x → P b = some y → P c = some z →\n    ∃ Q : System n, TreeLike Q ∧ Q a = x ∧ Q b = y ∧ Q c = z\n\ndef LinearHoles {n : ℕ} (P : PartialSystem n) : Prop :=\n  ∀ a b, P a = none → P b = none → a ≠ b → (taxa a ∩ taxa b).card ≤ 1\n\ndef LocalThree {n : ℕ} (P : PartialSystem n) : Prop :=\n  (∀ e : Scope 5 n, ThreeCompatible (partialPull P e)) ∧\n  (∀ e : Scope 6 n, ThreeCompatible (partialPull P e))\n\ndef LocalExtension {k n : ℕ} (P : PartialSystem n) (e : Scope k n) : Prop :=\n  ∃ Q : System k, TreeLike Q ∧ Extends Q (partialPull P e)\n\ndef supports6 : Fin 15 → Finset (Fin 6) :=\n  !['''+',\n    '.join(fset(s) for s in s6)+''']\n\ndef cell6 (i : Fin 15) : Cell 6 := (supports6 i).orderEmbOfFin (by fin_cases i <;> decide)\n\ndef sixRows : Fin 105 → Fin 15 → Fin 3 :=\n  !['''+',\n    '.join(vfun(v) for v in v6)+''']\n\n/-- Quartet indices for the five-set omitting a, ordered by its omitted leaf. -/\ndef fiveIndices : Fin 6 → Fin 5 → Fin 15 :=\n  !['''+',\n    '.join(vfun(v) for v in idx6)+''']\n\ndef fiveMasks : Finset (Finset (Fin 15)) :=\n  (univ : Finset (Fin 6)).image fun a => (univ : Finset (Fin 5)).image (fiveIndices a)\n\ndef triples {k : ℕ} (D : Finset (Fin k)) : Finset (Finset (Fin k)) := D.powersetCard 3\n\ndef Fits {k m : ℕ} (R : Fin m → Fin k → Fin 3) (D : Finset (Fin k)) (q : Fin k → Fin 3) : Prop :=\n  ∃ r : Fin m, ∀ i ∈ D, R r i = q i\n\ndef LocalFits {k m : ℕ} (R : Fin m → Fin k → Fin 3)\n    (C : Finset (Finset (Fin k))) (q : Fin k → Fin 3) : Prop :=\n  ∀ S ∈ C, Fits R S q\n\ndef counterDomain : Finset (Fin 15) := univ \\ {0,5}\ndef counterValues : Fin 15 → Fin 3 := ![0,0,0,0,1,0,0,1,1,2,0,1,1,2,2]\n\nend LinearQuartets\n'''
    target=ROOT/'lean/LinearQuartets/Defs.lean'
    if target.exists():
        # Only the four numerical data definitions are generated. The semantic
        # definitions in Defs.lean are maintained and reviewed as source.
        import re
        current=target.read_text()
        for name in ['fiveRows','supports6','sixRows','fiveIndices']:
            pattern=r'def '+name+r'[^\n]*[\s\S]*?(?=\n\n)'
            chunk=re.search(pattern,s).group()
            current=re.sub(pattern,lambda _:chunk,current,count=1)
        s=current
    target.write_text(s)

def make_cert(name,rows,D,C):
    C=[list(c) for c in C]
    cert=certificate(rows,list(D),C)
    (ROOT/'checks'/f'{name}.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    k=len(rows[0]);m=len(rows)
    out=['module','public import LinearQuartets.Certificate','','@[expose] public section','namespace LinearQuartets','open Finset','set_option autoImplicit false',f'def {name}Constraints : Finset (Finset (Fin {k})) := '+ fset(fset(c) for c in C)]
    for j,node in enumerate(cert['nodes']):
        if node[0]=='leaf': term=f'.leaf {node[1]}'
        elif node[0]=='bad':term='.bad '+fset(C[node[1]])
        else:term=f'.split {node[1]} c{node[2]} c{node[3]} c{node[4]}'
        out.append(f'private def c{j} : Certificate {k} {m} := {term}')
    out += [f'def {name}Certificate : Certificate {k} {m} := c{cert["root"]}', 'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',f'theorem {name}_checked :',f'    checkCertificate {"fiveRows" if m==15 else "sixRows"} {fset(D)} {name}Constraints',f'      (fun _ => none) {name}Certificate = true := by decide +kernel',f'end LinearQuartets','']
    (ROOT/f'lean/LinearQuartets/{name}.lean').write_text('\n'.join(out))
    return cert['counts']

if __name__=='__main__':
    make_data()
    allcounts={}
    allcounts['FiveFull']=make_cert('FiveFull',v5,list(range(5)),combinations(range(5),3))
    for miss in range(5):
        D=[i for i in range(5) if i!=miss]
        allcounts[f'FiveHole{miss}']=make_cert(f'FiveHole{miss}',v5,D,combinations(D,3))
    for miss in range(15):
        D=[i for i in range(15) if i!=miss]
        allcounts[f'SixHole{miss}']=make_cert(f'SixHole{miss}',v6,D,combinations(D,3))
    allcounts['SixClassify']=make_cert('SixClassify',v6,list(range(15)),[sorted(x) for x in idx6])
    (ROOT/'checks/certificate_counts.json').write_text(json.dumps(allcounts,indent=2)+'\n')
    print(json.dumps(allcounts,indent=2))
