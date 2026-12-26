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
    pairs = [pair for by_anchor in allpairs for row in by_anchor for pair in row]
    (ROOT/'lean/LinearQuartets/AnchorForcing.lean').write_text(render_forcing(pairs))
    imports=['module','public import LinearQuartets.SmallModels','public import LinearQuartets.AnchorForcing']
    imports += [f'public import LinearQuartets.SixAnchor{a}' for a in range(6)]
    imports += ['','@[expose] public section','namespace LinearQuartets','open Finset','set_option autoImplicit false','',
        'theorem six_anchor_extension (a : Fin 6) (q : Fin 15 → Fin 3)',
        '    (h : LocalFits sixRows (triples (anchorDomain a)) q) :',
        '    Fits sixRows (anchorDomain a) q := by','  fin_cases a']
    for a in range(6):
        D=[i for i,s in enumerate(s6) if a in s]
        imports += ['  · have hd : {'+','.join(map(str,D))+f'}} = anchorDomain {a} := by decide',
           f'    have he : SixAnchor{a}Constraints = triples (anchorDomain {a}) := congrArg triples hd',
           f'    have hh := certificate_sound sixRows _ SixAnchor{a}Constraints q (he.symm ▸ h)',
           f'      SixAnchor{a}Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor{a}_checked',
           '    exact hd ▸ hh']
    imports += ['','end LinearQuartets','']
    (ROOT/'lean/LinearQuartets/AnchorFinite.lean').write_text('\n'.join(imports))
    print(json.dumps(counts,indent=2))

def render_forcing(pairs):
    packed = []
    for a in range(6):
        block = pairs[a*105*15:(a+1)*105*15]
        packed.append(sum((j+16*k) << (8*i) for i,(j,k) in enumerate(block)))

    head = """module
public import LinearQuartets.Defs

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

/-- The two forcing support indices occupy one byte per row and position. -/
def anchorPairBits : Fin 6 → ℕ :=
  ![PACKED]

def anchorPair (a : Fin 6) (r : Fin 105) (i : Fin 15) : Fin 15 × Fin 15 :=
  let word := (anchorPairBits a) >>> (8 * (15 * r.val + i.val))
  (⟨word % 16 % 15, Nat.mod_lt _ (by decide)⟩,
   ⟨(word >>> 4) % 16 % 15, Nat.mod_lt _ (by decide)⟩)

private def forcingAt (a : Fin 6) (r : Fin 105) : Prop :=
  ∀ i, i ∉ anchorDomain a →
    (anchorPair a r i).1 ∈ anchorDomain a ∧
    (anchorPair a r i).2 ∈ anchorDomain a ∧
    ∀ s, sixRows s (anchorPair a r i).1 = sixRows r (anchorPair a r i).1 →
      sixRows s (anchorPair a r i).2 = sixRows r (anchorPair a r i).2 →
      sixRows s i = sixRows r i

private instance (a : Fin 6) (r : Fin 105) : Decidable (forcingAt a r) := by
  unfold forcingAt
  infer_instance

""".replace('PACKED',',\n    '.join(f'0x{word:x}' for word in packed))
    chunks = []
    for a in range(6):
        for cut in range(21):
            chunks += ['set_option maxRecDepth 30000 in', 'set_option maxHeartbeats 0 in',
                       f'private theorem forcing{a}_{cut} :',
                       f'    ∀ r : Fin 105, r.val / 5 = {cut} → forcingAt {a} r := by',
                       '  decide +kernel', '']
    tail = """theorem anchorPair_valid :
    ∀ a r i, i ∉ anchorDomain a →
      (anchorPair a r i).1 ∈ anchorDomain a ∧
      (anchorPair a r i).2 ∈ anchorDomain a ∧
      ∀ s, sixRows s (anchorPair a r i).1 = sixRows r (anchorPair a r i).1 →
        sixRows s (anchorPair a r i).2 = sixRows r (anchorPair a r i).2 →
        sixRows s i = sixRows r i := by
  intro a r
  have hb : r.val / 5 < 21 := by have h := r.isLt; omega
  fin_cases a
"""
    for a in range(6):
        tail += '  · interval_cases h : r.val / 5\n'
        for cut in range(21):
            tail += f'    · exact forcing{a}_{cut} r h\n'
    tail += '\nend LinearQuartets\n'
    return head+'\n'.join(chunks)+'\n'+tail

if __name__=='__main__':main()
