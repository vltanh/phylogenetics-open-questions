module

public import LineageMarginals.Native

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


lemma indicator_row (N : Network) (v : ℕ) (h : v ≠ N.root) (x : Configuration) (s : ℕ) :
    ind s (x.states v) ≤ ind s (added N x v) + ∑ u ∈ N.parents v, ind s (x.states u) := by
  have hn (u) (_ : u ∈ N.parents v) := (ind_unit s (x.states u)).1
  by_cases hs : s ∈ x.states v
  · rw [show ind s (x.states v) = 1 from ite_eq_left hs]
    by_cases he : s ∈ (N.parents v).biUnion x.states
    · obtain ⟨u,hu,hm⟩ := mem_biUnion.mp he
      have H : (1:ℚ) ≤ ∑ u ∈ N.parents v, ind s (x.states u) :=
        (show (1:ℚ) = ind s (x.states u) from (ite_eq_left hm).symm).le.trans
          (single_le_sum hn hu)
      exact H.trans (le_add_of_nonneg_left (ind_unit _ _).1)
    have ha : s ∈ added N x v := by rw [added,ite_eq_right h];exact mem_sdiff.mpr ⟨hs,he⟩
    rw [show ind s (added N x v) = 1 from ite_eq_left ha]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  rw [show ind s (x.states v) = 0 from ite_eq_right hs]
  exact add_nonneg (ind_unit _ _).1 (sum_nonneg hn)

lemma parent_sum (hm : feasible N (factorRegions N) S label P mu) (hv : v ∈ N.nodes)
    (f : Finset ℕ → ℚ) :
    (∑ i ∈ N.parents v, avg (factorRegions N) S mu i (fun x => f (x.states i))) =
      avg (factorRegions N) S mu v (fun x => ∑ i ∈ N.parents v, f (x.states i)) := by
  rw [← avg_sum (f:=fun i x => f (x.states i))]
  exact sum_congr rfl fun i hi => parent_avg hm hv hi f

lemma valid_internal (hv : v ∈ N.internal.erase N.root) : v ∈ N.nodes :=
  (mem_sdiff.mp (mem_erase.mp hv).2).1

lemma change_bound (hm : feasible N (factorRegions N) S label P mu)
    (hv : v ∈ N.internal.erase N.root) (s : ℕ) :
    (projectPPS N S mu).a v s - ∑ i ∈ N.parents v, (projectPPS N S mu).a i s ≤
      (projectPPS N S mu).change v s := by
  apply sub_le_iff_le_add.mpr
  simp only [projectPPS]
  rw [parent_sum hm (valid_internal hv) (ind s)]
  simp only [avg,← sum_add_distrib,← mul_add]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (indicator_row N v (mem_erase.mp hv).1 x s) (hm.2.1 _ (valid_internal hv) x hx).1

lemma node_capacity (hm : feasible N (factorRegions N) S label P mu)
    (hv : v ∈ N.internal.erase N.root) :
    (projectPPS N S mu).mass S v ≤ ∑ i ∈ N.parents v, (projectPPS N S mu).mass S i := by
  simp only [mass_projection]
  rw [parent_sum hm (valid_internal hv) (fun A => (A.card : ℚ))]
  apply weighted_le hm (valid_internal hv)
  intro x hx hp
  exact_mod_cast (factor_valid hm (valid_internal hv) hx hp).2.2.2 (mem_erase.mp hv).1

lemma positive_mass (hm : feasible N (factorRegions N) S label P mu)
    (hv : v ∈ N.nodes) : 1 ≤ (projectPPS N S mu).mass S v := by
  rw [mass_projection,← avg_const hm hv 1]
  apply weighted_le hm hv
  intro x hx hp
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    (card_pos.mpr (factor_valid hm hv hx hp).1).ne'

lemma root_mass (hm : feasible N (factorRegions N) S label P mu) :
    (projectPPS N S mu).mass S N.root = 1 := by
  rw [mass_projection,← avg_const hm (root_node N) 1]
  apply weighted_congr hm (root_node N)
  intro x hx hp
  exact_mod_cast (factor_valid hm (root_node N) hx hp).2.1 rfl

lemma leaf_parent (hN : N.Binary) (he : (i,v) ∈ N.arcs) (hv : v ∈ N.leaves) :
    v ≠ N.root ∧ N.parents v = {i} := by
  have hi := parent_iff.mpr he
  have hne : v ≠ N.root := by
    intro h
    rw [h] at hi
    have hu := (card_pos.mpr ⟨_,hi⟩).ne'
    exact hu hN.1
  have hd := (hN.2.2.2 _ (mem_filter.mp hv).1 hne).resolve_right
    (fun ht => Nat.zero_ne_one ((mem_filter.mp hv).2.symm.trans ht.2))
  exact ⟨hne,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by rw [card_singleton];exact hd.1.le)).symm⟩

lemma leaf_native (hN : N.Binary) (hm : feasible N (factorRegions N) S label P mu)
    (he : (i,v) ∈ N.arcs) (hv : v ∈ N.leaves) :
    Unit ((projectPPS N S mu).leafChange v) ∧
    1 - (projectPPS N S mu).a i (label v) = (projectPPS N S mu).leafChange v := by
  have hp := (arc_nodes he).1
  have hn := (arc_nodes he).2
  have hunit : Unit ((projectPPS N S mu).a i (label v)) :=
    avg_unit hm hp (fun _ _ _ => ind_unit _ _)
  obtain ⟨hne,hh⟩ := leaf_parent hN he hv
  have heq : 1 - (projectPPS N S mu).a i (label v) = (projectPPS N S mu).leafChange v := by
    simp only [projectPPS]
    rw [parent_avg hm hn (parent_iff.mpr he) (ind (label v)),← avg_const hm hn 1]
    simp only [avg,← sum_sub_distrib,← mul_sub]
    refine weighted_congr hm hn (f:=fun x => 1 - ind (label v) (x.states i)) ?_
    intro x hx hp
    have ht := (factor_valid hm hn hx hp).2.2.1 hv
    by_cases hy : label v ∈ x.states i
    · simp [charge,hne,ht,hh,ind,hy,sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hy)]
    simp [charge,hne,ht,hh,ind,hy,sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hy)]
  rw [← heq]
  exact ⟨⟨sub_nonneg.mpr hunit.2,sub_le_self _ hunit.1⟩,rfl⟩

end LineageMarginals
