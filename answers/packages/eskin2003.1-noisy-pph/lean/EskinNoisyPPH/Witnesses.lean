module

public import EskinNoisyPPH.Defs

public section

open scoped BigOperators

namespace EskinNoisyPPH

variable {n m : ℕ}

private theorem below_parent (t : EventTree m) (u : Fin (m + 1)) (j : Fin m) :
    below t u j ↔ u = j.succ ∨ below t (t.parent u) j := by
  constructor
  · rintro ⟨_ | k, hk⟩
    · exact Or.inl hk
    · exact Or.inr ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem changing_edge (t : EventTree m) (r : Hap m) {u : Fin (m + 1)} {j : Fin m}
    (h : eventLabel t r u j ≠ eventLabel t r (t.parent u) j) : u = j.succ := by
  classical
  by_contra hn
  have eqBelow : below t u j ↔ below t (t.parent u) j := by
    rw [below_parent]
    simp [hn]
  exact h (by simp [eventLabel, eqBelow])

private theorem root_label (t : EventTree m) (r : Hap m) : eventLabel t r 0 = r := by
  classical
  have hzero (k : ℕ) : (t.parent^[k]) 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, t.rootFixed, ih]
  funext j
  have hn : ¬ below t 0 j := by
    rintro ⟨k, hk⟩
    rw [hzero] at hk
    have he := congrArg Fin.val hk
    simp at he
  simp [eventLabel, hn]

/-- Every placement on a rooted single-event tree gives a labelled perfect-phylogeny witness. -/
theorem event_placement_admits_tree (fixed : Option (Hap m)) (t : EventTree m)
    (r : Hap m) (placement : Fin n → Bool → Fin (m + 1))
    (allowed : allowsRoot fixed r) :
    admitsTree fixed (fun i copy => eventLabel t r (placement i copy)) := by
  refine ⟨m, ⟨0, t.parent, t.rootFixed, t.reachesRoot, eventLabel t r, placement, ?_⟩, ?_, ?_⟩
  · intro j u w hu hw
    exact (changing_edge t r hu).trans (changing_edge t r hw).symm
  · simpa only [root_label] using allowed
  · intro i copy
    rfl

/-- Duplicating the first compatible copy preserves a rooted tree witness. -/
theorem first_copies_admit_tree (fixed : Option (Hap m)) (h : Phase n m)
    (ht : admitsTree fixed h) : admitsTree fixed (firstCopies h) := by
  obtain ⟨v, t, hr, hs⟩ := ht
  exact ⟨v, {t with sample := fun i _ => t.sample i false}, hr, fun i _ => hs i false⟩

/-- Duplicating the first copy cannot raise the unit cost of homozygous corrections. -/
theorem copying_first_never_increases_cost (observed : Fin n → Hap m) (h : Phase n m) :
    totalCost (homozygousCosts observed) (firstCopies h) ≤
      totalCost (homozygousCosts observed) h := by
  unfold totalCost
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  cases ho : observed i j <;> cases ha : h i false j <;> cases hb : h i true j <;>
    simp [homozygousCosts, firstCopies, call, ho, ha]

/-- The edge charge is determined by the number of copies descending from its event. -/
theorem placement_cost_by_counts (data : Calls m) (t : EventTree m) (r : Hap m)
    (u v : Fin (m + 1)) :
    letI := Classical.propDecidable
    placementCost data t r u v =
      ∑ j, costOnEdge data r j ((if below t u j then 1 else 0) + (if below t v j then 1 else 0)) := by
  classical
  unfold placementCost
  apply Finset.sum_congr rfl
  intro j _
  by_cases hu : below t u j <;> by_cases hv : below t v j <;>
    cases hr : r j <;> simp [eventLabel, costOnEdge, hu, hv, hr, call]

/-- Complete homozygous unit-cost instances can be optimized over duplicated binary rows. -/
theorem rooted_homozygous_reduction (observed : Fin n → Hap m) (K : ℕ) :
    (∃ h, admitsTree (some (zeroAnc m)) h ∧
      totalCost (homozygousCosts observed) h ≤ (K : Cost)) ↔
    (∃ corrected : Fin n → Hap m, admitsTree (some (zeroAnc m)) (doubleCopies corrected) ∧
      totalCost (homozygousCosts observed) (doubleCopies corrected) ≤ (K : Cost)) := by
  constructor
  · rintro ⟨h, ht, hc⟩
    exact ⟨fun i => h i false, first_copies_admit_tree _ h ht,
      (copying_first_never_increases_cost observed h).trans hc⟩
  · rintro ⟨h, ht, hc⟩
    exact ⟨doubleCopies h, ht, hc⟩

end EskinNoisyPPH
