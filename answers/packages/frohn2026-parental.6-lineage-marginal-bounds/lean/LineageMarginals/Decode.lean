module

public import LineageMarginals.Integral

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


variable {p : PPS}

lemma decode_nonempty (ht : N.TreeChild) (hf : p.feasible N S label true)
    (hv : v ∈ N.internal) : ((decodePPS N S label p).states v).Nonempty := by
  have h := native_positive N ht S label p _ hf v hv
  rw [← decode_mass hf hv] at h
  exact one_le_card.mp (by exact_mod_cast h)

lemma decode_legal (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (hc : ∀ v ∈ N.leaves, label v ∈ S) (hp : validPins N S P)
    (hf : p.feasible N S label true)
    (hpin : ∀ q ∈ P, p.a q.1 q.2.1 = if q.2.2 then 1 else 0) :
    legal N S label P (decodePPS N S label p) := by
  refine ⟨decode_support,?_,?_⟩
  · intro v hv
    by_cases hl : v ∈ N.leaves
    · obtain ⟨i,he,hs⟩ := leaf_incoming ht.1 hr hl
      rw [validNode,decode_leaf p hc hl]
      refine ⟨singleton_nonempty _,fun _ => card_singleton _,fun _ => rfl,?_⟩
      rw [hs,sum_singleton,card_singleton]
      exact fun _ => one_le_card.mpr (decode_nonempty ht hf (source_internal he))
    have hi := mem_sdiff.mpr ⟨hv,hl⟩
    refine ⟨decode_nonempty ht hf hi,?_,fun h => (hl h).elim,?_⟩
    · rintro rfl
      have he := le_antisymm hf.2.2.1 (native_positive N ht S label p _ hf N.root hr)
      rw [← decode_mass hf hr] at he
      exact_mod_cast he
    intro hn
    have hu := hf.2.1 v (mem_erase.mpr ⟨hn,hi⟩)
    rw [← decode_mass hf hi,← sum_congr rfl (fun u hu =>
      decode_mass hf (source_internal (parent_iff.mp (show u ∈ N.parents v from hu))))] at hu
    exact_mod_cast hu
  intro q hq
  obtain ⟨hv,hs⟩ := hp q hq
  rw [pinOK,decode_state hv hs,hpin q hq]
  cases q.2.2 <;> norm_num

lemma decoded_change (hf : p.feasible N S label true) (hv : v ∈ N.internal.erase N.root)
    {s : ℕ} (hs : s ∈ S) :
    ind s (added N (decodePPS N S label p) v) ≤ p.change v s := by
  have h := hf.2.2.2.1 v hv s hs
  unfold ind
  split
  next ha =>
    rw [added,ite_eq_right (mem_erase.mp hv).1] at ha
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    have h₁ : p.a v s = 1 := (decode_state (mem_erase.mp hv).2 hs).mp hm
    have h₀ : ∑ u ∈ N.parents v, p.a u s = 0 := by
      apply sum_eq_zero
      intro u hu
      have hi := source_internal (parent_iff.mp hu)
      exact ((hf.1 u hi s hs).2 rfl).resolve_right fun he =>
        hn (mem_biUnion.mpr ⟨u,hu,(decode_state hi hs).mpr he⟩)
    simpa [h₁,h₀] using h.2.2
  exact h.1.1

lemma decoded_leaf_cost (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (hc : ∀ v ∈ N.leaves, label v ∈ S) (hf : p.feasible N S label true)
    (hv : v ∈ N.leaves) :
    (charge N (decodePPS N S label p) v : ℚ) ≤ p.leafChange v := by
  obtain ⟨i,he,hs⟩ := leaf_incoming ht.1 hr hv
  have h := (hf.2.2.2.2 (i,v) he hv).2.2.2
  change 1 - p.a i (label v) ≤ p.leafChange v at h
  rw [← decoded_ind hf (source_internal he) (hc v hv)] at h
  by_cases hl : label v ∈ (decodePPS N S label p).states i
  · simpa [charge,target_nonroot ht.1 he,decode_leaf p hc hv,hs,
      sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hl),ind,hl] using h
  simpa [charge,target_nonroot ht.1 he,decode_leaf p hc hv,hs,
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hl),ind,hl] using h

lemma decoded_cost (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (hc : ∀ v ∈ N.leaves, label v ∈ S) (hf : p.feasible N S label true) :
    (globalCost N (decodePPS N S label p) : ℚ) ≤ p.objective N S := by
  let z := decodePPS N S label p
  let f (v) : ℚ := charge N z v
  have h₀ : f N.root = 0 := by simp [f,charge]
  have h₁ : (∑ v ∈ N.internal.erase N.root, f v) = ∑ v ∈ N.internal, f v := by
    rw [← add_sum_erase _ f hr,h₀,zero_add]
  have h₂ : ∑ v ∈ N.internal, f v + ∑ v ∈ N.leaves, f v = ∑ v ∈ N.nodes, f v :=
    sum_sdiff (filter_subset _ _)
  rw [globalCost,Nat.cast_sum,PPS.objective]
  change (∑ v ∈ N.nodes, f v) ≤ _
  rw [← h₂,← h₁]
  refine add_le_add (sum_le_sum fun v hv => ?_)
    (sum_le_sum fun v hv => decoded_leaf_cost ht hr hc hf hv)
  unfold f
  rw [charge_added,← ind_sum ((added_sub _ _ _).trans (states_sub decode_support v))]
  exact sum_le_sum fun _ hs => decoded_change hf hv hs

end LineageMarginals
