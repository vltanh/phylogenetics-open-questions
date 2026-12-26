module
public import TernaryTree.Cuts
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem switch (t f bad : Family) (ht : Tree t) (hf : Tree f)
    (stop : Plan t f bad) : Reduced t f bad := by
  intro s sf
  by_cases exc : s ∈ bad
  · exact Or.inl exc
  right
  by_cases st : s ∈ t
  · exact Or.inl st
  right
  by_cases gap : Gap t f s
  · exact Or.inl gap
  right
  obtain ⟨r,repl,reject⟩ := stop s sf exc st gap
  by_contra n
  have ok (a : Block) (ar : a ∈ r) (w : Block) (we : w ∈ f.erase s) : Lam a w := by
    obtain ⟨b,h⟩ := repl a ar
    obtain ⟨ws,wf⟩ := mem_erase.mp we
    by_contra hbad
    apply n
    refine ⟨a,b,h,w,wf,?_⟩
    have lam := hf w wf s sf
    obtain ⟨_,_,_,e,_⟩ := h
    simp only [Straddles,Touch,Lam,ssubset_def,subset_iff,Finset.ext_iff,
      mem_union,mem_inter,notMem_empty] at lam e hbad ws ⊢
    grind
  have tr (a : Block) (h : a ∈ r) : a ∈ t := by
    obtain ⟨_,g⟩ := repl a h
    exact g.1
  apply reject
  intro a ha b hb
  rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with k|k
  · exact hf a (mem_of_mem_erase h) b (mem_of_mem_erase k)
  · have l := ok b k a h
    unfold Lam at *
    rw [inter_comm]
    tauto
  · exact ok a h b k
  exact ht a (tr a h) b (tr b k)

theorem side (f : Family) (hf : Tree f) (non : ∀ a ∈ f, a.Nonempty) (w v : Block) (wf : w ∈ f)
    (vf : v ∈ f) (ne : v ≠ w) (p : ℕ ⊕ Block) (on : Incident f v p) :
    Inside w p ↔ v ⊂ w := by
  cases p with
  | inl i =>
    change v = {i} at on
    subst v
    rw [ssubset_iff_subset_ne]
    simp only [Inside,singleton_subset_iff,ne_eq,ne,not_false_eq_true,and_true]
  | inr b =>
    change b ⊂ w ↔ _
    rcases (show b = v ∨ Child f b v from on) with h|⟨bf,bv,adj⟩
    · rw [h]
    refine ⟨fun h => ?_,ssubset_trans bv⟩
    by_contra n
    rcases hf v vf w wf with l|l|l
    · exact n (Finset.ssubset_iff_subset_ne.mpr ⟨l,ne⟩)
    · exact adj w wf h (Finset.ssubset_iff_subset_ne.mpr ⟨l,Ne.symm ne⟩)
    have sub := subset_inter bv.1 h.1
    rw [l] at sub
    exact (non b bf).ne_empty (Subset.antisymm sub (empty_subset _))

theorem branch (f : Family) (hf : Tree f) (non : ∀ a ∈ f, a.Nonempty) (w u v : Block) (child : Child f u w)
    (wf : w ∈ f) (vf : v ∈ f) (ne : v ≠ w)
    (p : ℕ ⊕ Block) (on : Incident f v p) :
    Below u p ↔ v ⊆ u := by
  cases p with
  | inl i =>
    change v = {i} at on
    subst v
    simp [Below]
  | inr b =>
    change b ⊆ u ↔ _
    rcases (show b = v ∨ Child f b v from on) with h|⟨bf,bv,adj⟩
    · rw [h]
    refine ⟨fun h => ?_,fun sub => bv.1.trans sub⟩
    by_contra n
    have ub : u = b := by
      by_contra d
      have bu := Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm d⟩
      have uv : u ⊂ v := by
        rcases hf u child.1 v vf with l|l|l
        · exact ⟨l,n⟩
        · exact False.elim (n l)
        have sub := subset_inter h bv.1
        rw [l] at sub
        have bn := non b bf
        exact False.elim (bn.ne_empty (Subset.antisymm sub (empty_subset _)))
      exact adj u child.1 bu uv
    subst b
    rcases hf v vf w wf with l|l|l
    · exact child.2.2 v vf bv (Finset.ssubset_iff_subset_ne.mpr ⟨l,ne⟩)
    · exact adj w wf child.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨l,Ne.symm ne⟩)
    have sub := subset_inter bv.1 child.2.1.1
    rw [l] at sub
    have nn := non u child.1
    exact nn.ne_empty (Subset.antisymm sub (empty_subset _))

end TernaryTree
