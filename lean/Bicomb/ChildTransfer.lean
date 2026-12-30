module

public import Bicomb.ChildConsistency

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {v w : ℕ → ℕ → ℝ} {c s x : Labels}

theorem extension_proportional (hp : ProbabilityLaw p) (hs : s.Nonempty)
    (hc : c.Nonempty) (hd : Disjoint s c)
    (hpos : 0 < mass p (s ∪ c) (fun h => c ∈ h)) {z : ℝ}
    (he : ∀ t, Binary s t → extensionMass p s c t = z * p s t) :
    Eliminate p (s ∪ c) c := by
  have e := extension_total hp hs hd
  rw [Finset.sum_congr rfl (fun t ht => he t (mem_trees.mp ht)),← Finset.mul_sum,
    binary_total hp hs,mul_one] at e
  rw [← e] at hpos
  apply (elimination_of_joint hp hc (clade_proper hs hd) hpos ?_).2
  rw [Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint hd]
  exact he

/-- Inheritance of a group test after adjoining a singleton sibling to the survivor. -/
theorem HasChildren.transfer (hv : HasChildren p q v) (hw : HasChildren q q w)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hep : Exchangeable p) (heq : Exchangeable q)
    (hsp : SamplingConsistent p) (hsq : SamplingConsistent q)
    (hs : s.Nonempty) (hc : c.Nonempty) (hd : Disjoint s c)
    {i : ℕ} (hi : i ∉ s ∪ c) (hg : Eliminate p (s ∪ {i} ∪ c) c) :
    Eliminate q (s ∪ c) c := by
  have hsi : Disjoint s {i} := Finset.disjoint_singleton_right.mpr fun h =>
    hi (Finset.mem_union_left _ h)
  have hci : Disjoint {i} c := Finset.disjoint_singleton_left.mpr fun h =>
    hi (Finset.mem_union_right _ h)
  have hd' := Finset.disjoint_union_left.mpr ⟨hd,hci⟩
  let z := (mass p (s ∪ {i} ∪ c) (fun h => c ∈ h) * v s.card 1 -
    v c.card (s.card+1) * w s.card 1 - v s.card (1+c.card) *
      mass q ({i} ∪ c) (fun h => c ∈ h)) / v (s.card+c.card) 1
  have hm := Finset.card_pos.mpr hs
  have hz : 0 < v (s.card+c.card) 1 := by
    rw [hv.symm hq _ _ (by omega) one_pos]
    exact hv.edge_pos hp hq hep hsp (by omega)
  refine extension_proportional hq hs hc hd
    (clade_positive hq heq hsq hc Finset.subset_union_right) (z := z) ?_
  intro t ht
  have e := hv.joint hp hq ht (Binary.leaf i) hsi hc hd'
  rw [extension_elim hd' hg,hv ht (Binary.leaf i) hsi,hw ht (Binary.leaf i) hsi,
    extension_leaf hq,leaf_mass hq,Finset.card_singleton] at e
  unfold z
  rw [div_mul_eq_mul_div,eq_div_iff hz.ne']
  linear_combination -e

theorem HasChildren.transfer_pair_through (hv : HasChildren p q v) (hw : HasChildren q q w)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hep : Exchangeable p) (heq : Exchangeable q)
    (hsp : SamplingConsistent p) (hsq : SamplingConsistent q)
    {N : ℕ} (hg : PairsThrough p N) : PairsThrough q (N-1) := by
  intro x c hn hc hcx
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  obtain ⟨i,hi⟩ := ((x \ c) ∪ c).exists_notMem
  have e := hv.transfer hw hp hq hep heq hsp hsq hs (Finset.card_pos.mp (by omega : 0 < c.card))
    Finset.sdiff_disjoint hi (hg _ _ (by
      rw [Finset.union_right_comm,Finset.sdiff_union_of_subset hcx.1]
      have := Finset.card_union_le x {i}
      rw [Finset.card_singleton] at this
      have := Finset.card_lt_card hcx
      omega) hc (clade_proper (hs.mono Finset.subset_union_left)
      (Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint,
        Finset.disjoint_singleton_left.mpr fun h => hi (Finset.mem_union_right _ h)⟩)))
  rwa [Finset.sdiff_union_of_subset hcx.1] at e

theorem HasChildren.transfer_all (hv : HasChildren p q v) (hw : HasChildren q q w)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hep : Exchangeable p) (heq : Exchangeable q)
    (hsp : SamplingConsistent p) (hsq : SamplingConsistent q)
    (hg : AllElimination p) : AllElimination q := by
  intro x c hc hcx
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  obtain ⟨i,hi⟩ := ((x \ c) ∪ c).exists_notMem
  have e := hv.transfer hw hp hq hep heq hsp hsq hs hc Finset.sdiff_disjoint hi
    (hg _ _ hc (clade_proper (hs.mono Finset.subset_union_left)
      (Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint,
        Finset.disjoint_singleton_left.mpr fun h => hi (Finset.mem_union_right _ h)⟩)))
  rwa [Finset.sdiff_union_of_subset hcx.1] at e

end Bicomb
