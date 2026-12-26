module
public import TernaryTree.Witness
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem gap_shape (t f : Family) (s d : Block) (ht : Tree t) (dt : d ∈ t)
    (g : Gap t f s) (cross : Cross s d) :
    ∃ p ∈ t, ∃ q ∈ t, q ⊆ d ∧ d ⊆ p ∧ q.Nonempty ∧
        s = p \ q ∧ (p ∈ f ∨ q ∈ f) := by
  obtain ⟨p,pt,q,qt,sub,e,comp⟩ := g
  have l := ht d dt p pt
  have r := ht d dt q qt
  refine ⟨p,pt,q,qt,?_,?_,?_,e,comp⟩ <;>
    simp only [Lam,Cross,Touch,subset_iff,Finset.ext_iff,mem_inter,mem_sdiff,
      Finset.Nonempty,notMem_empty] at l r e cross ⊢ <;> grind

theorem gap_hit (t f : Family) (s u d : Block) (ht : Tree t) (hf : Tree f)
    (dt : d ∈ t) (sf : s ∈ f) (fu : u ∈ f) (gs : Gap t f s) (gu : Gap t f u)
    (cs : Cross s d) (cu : Cross u d) (low : u.card ≤ s.card)
    (x y : ℕ) (xs : x ∈ s) (ys : y ∈ s) (xd : x ∈ d) (yd : y ∉ d) :
    u ⊆ s ∧ (x ∈ u ∨ y ∈ u) := by
  obtain ⟨p,pt,q,_,qd,dp,qn,e,_⟩ := gap_shape t f s d ht dt gs cs
  obtain ⟨a,at',b,_,bd,da,_,i,comp⟩ := gap_shape t f u d ht dt gu cu
  have l := ht p pt a at'
  have su : u ⊆ s := by
    by_cases h : s ⊆ u
    · exact (eq_of_subset_of_card_le h low).symm.subset
    have m := hf s sf u fu
    simp only [Lam,Cross,Touch,subset_iff,Finset.ext_iff,mem_inter,mem_sdiff,
      notMem_empty] at h m l cs cu qd dp bd da e i ⊢
    grind
  refine ⟨su,?_⟩
  have k : Lam a s ∨ Lam b s := comp.imp (fun v => hf a v s sf) (fun v => hf b v s sf)
  simp only [Lam,subset_iff,Finset.ext_iff,mem_inter,mem_sdiff,
    Finset.Nonempty,notMem_empty] at qn k qd dp bd da e i su
  grind

theorem group_hit (t f bad : Family) (s d : Block) (ht : Tree t) (hf : Tree f)
    (dt : d ∈ t) (red : Reduced t f bad) (force : Forced t f s) (cross : Cross s d)
    (x y : ℕ) (xs : x ∈ s) (ys : y ∈ s) (xd : x ∈ d) (yd : y ∉ d) :
    ∃ w ∈ bad, w ⊆ s ∧ (x ∈ w ∨ y ∈ w) := by
  obtain ⟨a,b,g,start⟩ := force
  have ns : s ∉ t := by
    intro st
    have l := ht s st d dt
    simp only [Lam,Cross,Touch,subset_iff,Finset.ext_iff,mem_inter,notMem_empty] at l cross
    grind
  obtain ⟨w,wb,wf,small,h⟩ := witness t f bad s a b ht red g ns start
  obtain ⟨at',bt,dis,e,comp⟩ := g
  have l := ht a at' d dt
  have r := ht b bt d dt
  have k : Lam a w ∨ Lam b w := comp.imp (fun v => hf a v w wf) (fun v => hf b v w wf)
  refine ⟨w,wb,small.1,?_⟩
  simp only [Lam,Cross,Straddles,Touch,subset_iff,Finset.ext_iff,mem_inter,mem_union,
    notMem_empty] at l r k cross e h dis
  grind

end TernaryTree
