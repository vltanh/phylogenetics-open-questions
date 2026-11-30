#!/usr/bin/env python3
"""Generate six anchored-completion certificates and two-entry forcing witnesses."""
from itertools import combinations
from pathlib import Path
import json
from generate import make_cert,v6,s6,vfun
from trees import data
ROOT=Path(__file__).resolve().parents[1]

def main():
    _,bits,_,_=data(6)
    counts={};allpairs=[]
    for a in range(6):
        D=[i for i,s in enumerate(s6) if a in s]
        counts[f'SixAnchor{a}']=make_cert(f'SixAnchor{a}',v6,D,combinations(D,3))
        table=[]
        for r in v6:
            pairs=[]
            for i,s in enumerate(s6):
                if a in s:pairs.append((i,i));continue
                pair=next((j,k) for j,k in combinations(D,2)
                          if bits[3*j+r[j]]&bits[3*k+r[k]]&~bits[3*i+r[i]]==0)
                pairs.append(pair)
            table.append(pairs)
        allpairs.append(table)
    (ROOT/'checks/anchor_certificate_counts.json').write_text(json.dumps(counts,indent=2)+'\n')
    def line(row):return '!['+','.join(f'({j},{k})' for j,k in row)+']'
    out=['module','public import LinearQuartets.Defs','','@[expose] public section',
         'namespace LinearQuartets','open Finset','set_option autoImplicit false',
         '/-- Two anchored entries that force a given nonanchored quartet. -/',
         'def anchorPair : Fin 6 → Fin 105 → Fin 15 → Fin 15 × Fin 15 :=',
         '  !['+',\n    '.join('!['+',\n      '.join(line(row) for row in table)+']' for table in allpairs)+']',
         '', 'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
         'theorem anchorPair_valid :',
         '    ∀ a r i, i ∉ anchorDomain a →',
         '      (anchorPair a r i).1 ∈ anchorDomain a ∧',
         '      (anchorPair a r i).2 ∈ anchorDomain a ∧',
         '      ∀ s, sixRows s (anchorPair a r i).1 = sixRows r (anchorPair a r i).1 →',
         '        sixRows s (anchorPair a r i).2 = sixRows r (anchorPair a r i).2 →',
         '        sixRows s i = sixRows r i := by decide +kernel',
         '', 'end LinearQuartets','']
    (ROOT/'lean/LinearQuartets/AnchorForcing.lean').write_text('\n'.join(out))
    imports=['module','public import LinearQuartets.SmallModels','public import LinearQuartets.AnchorForcing']
    imports += [f'public import LinearQuartets.SixAnchor{a}' for a in range(6)]
    imports += ['','@[expose] public section','namespace LinearQuartets','open Finset','set_option autoImplicit false','',
        'theorem six_anchor_extension (a : Fin 6) (q : Fin 15 → Fin 3)',
        '    (h : LocalFits sixRows (triples (anchorDomain a)) q) :',
        '    Fits sixRows (anchorDomain a) q := by','  fin_cases a']
    for a in range(6):
        D=[i for i,s in enumerate(s6) if a in s]
        imports += [f'  · have he : SixAnchor{a}Constraints = triples (anchorDomain {a}) := by decide',
           '    have hd : {'+','.join(map(str,D))+f'}} = anchorDomain {a} := by decide',
           f'    have hh := certificate_sound sixRows _ SixAnchor{a}Constraints q (he.symm ▸ h)',
           f'      SixAnchor{a}Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor{a}_checked',
           '    exact hd ▸ hh']
    imports += ['','end LinearQuartets','']
    (ROOT/'lean/LinearQuartets/AnchorFinite.lean').write_text('\n'.join(imports))
    print(json.dumps(counts,indent=2))

if __name__=='__main__':main()
