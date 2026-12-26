module

public import CharacterJoins.Defs

public section

open scoped BigOperators
open CharacterJoinsChallenge

namespace CharacterJoins

theorem one_edge_attached_minimum {s : ℕ} (admissible : Allowed s) (inside : Fin s → ℕ)
    (best : ℕ) (hBest : IsLeast { value | ∃ a ∈ admissible, inside a = value } best)
    (parent : Fin s) :
    IsLeast { value | ∃ a ∈ admissible, inside a + unitCost parent a = value }
      (best + attachCost (minimizingStates admissible inside best) parent) := by
  have hLower (a : Fin s) (ha : a ∈ admissible) : best ≤ inside a :=
    hBest.2 ⟨a, ha, rfl⟩
  by_cases hp : parent ∈ minimizingStates admissible inside best
  · have hm := Finset.mem_filter.mp hp
    rw [show attachCost (minimizingStates admissible inside best) parent = 0 by simp [attachCost, hp],
      add_zero]
    refine ⟨⟨parent, hm.1, by simp [unitCost, hm.2]⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (hLower a ha).trans (Nat.le_add_right _ _)
  · rw [show attachCost (minimizingStates admissible inside best) parent = 1 by simp [attachCost, hp]]
    obtain ⟨a, ha, he⟩ := hBest.1
    have ha' : parent ≠ a := by
      intro e
      subst a
      exact hp (Finset.mem_filter.mpr ⟨ha, he⟩)
    refine ⟨⟨a, ha, by simp [unitCost, ha', he]⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hl := hLower c hc
    by_cases e : parent = c
    · subst c
      have hne : inside parent ≠ best := fun h => hp (Finset.mem_filter.mpr ⟨hc, h⟩)
      simp [unitCost]
      omega
    · simp [unitCost, e, hl]

theorem fitch_merge_at_a_root {s : ℕ} (left right : Allowed s)
    (hL : left.Nonempty) (_hR : right.Nonempty) :
    IsLeast { value | ∃ a, attachCost left a + attachCost right a = value }
      (mergedCharge left right) ∧
    ∀ a, a ∈ mergedStates left right ↔
      attachCost left a + attachCost right a = mergedCharge left right := by
  by_cases h : (left ∩ right).Nonempty
  · simp only [mergedCharge, mergedStates, ite_eq_left h]
    obtain ⟨a, ha⟩ := h
    have ha' := Finset.mem_inter.mp ha
    refine ⟨⟨⟨a, by simp [attachCost, ha'.1, ha'.2]⟩, ?_⟩, ?_⟩
    · intro value _
      exact Nat.zero_le value
    · intro b
      by_cases hl : b ∈ left <;> by_cases hr : b ∈ right <;> simp [attachCost, hl, hr]
  · obtain ⟨a, ha⟩ := hL
    have hNotBoth (b : Fin s) (hl : b ∈ left) (hr : b ∈ right) : False :=
      h ⟨b, Finset.mem_inter.mpr ⟨hl, hr⟩⟩
    have hna : a ∉ right := hNotBoth a ha
    simp only [mergedCharge, mergedStates, ite_eq_right h]
    refine ⟨⟨⟨a, by simp [attachCost, ha, hna]⟩, ?_⟩, ?_⟩
    · rintro _ ⟨b, rfl⟩
      by_cases hl : b ∈ left <;> by_cases hr : b ∈ right
      · exact (hNotBoth b hl hr).elim
      · simp [attachCost, hl, hr]
      · simp [attachCost, hl, hr]
      · simp [attachCost, hl, hr]
    · intro b
      by_cases hl : b ∈ left <;> by_cases hr : b ∈ right
      · exact (hNotBoth b hl hr).elim
      · simp [attachCost, hl, hr]
      · simp [attachCost, hl, hr]
      · simp [attachCost, hl, hr]

private def localDiff {s : ℕ} (w : ℕ) (l r : Allowed s) (a : Fin s) : ℤ :=
  (w : ℤ) * (attachCost l a : ℤ) - (w : ℤ) * (attachCost r a : ℤ)

private def localMargin {s : ℕ} (w : ℕ) (l r : Allowed s) : ℤ :=
  if (r \ l).Nonempty then w else 0

private theorem local_diff_le {s : ℕ} (w : ℕ) (l r : Allowed s) (a : Fin s) :
    localDiff w l r a ≤ localMargin w l r := by
  by_cases h : (r \ l).Nonempty
  · by_cases hl : a ∈ l <;> by_cases hr : a ∈ r <;>
      simp [localDiff, localMargin, attachCost, h, hl, hr]
  · by_cases hl : a ∈ l <;> by_cases hr : a ∈ r
    · simp [localDiff, localMargin, attachCost, h, hl, hr]
    · simp [localDiff, localMargin, attachCost, h, hl, hr]
    · exact (h ⟨a, Finset.mem_sdiff.mpr ⟨hr, hl⟩⟩).elim
    · simp [localDiff, localMargin, attachCost, h, hl, hr]

private theorem local_margin_attained {s : ℕ} (w : ℕ) (l r : Allowed s)
    (hr : r.Nonempty) : ∃ a, localDiff w l r a = localMargin w l r := by
  by_cases h : (r \ l).Nonempty
  · have hh := h
    obtain ⟨a, ha⟩ := hh
    have ha' := Finset.mem_sdiff.mp ha
    exact ⟨a, by simp [localDiff, localMargin, attachCost, h, ha'.1, ha'.2]⟩
  · obtain ⟨a, ha⟩ := hr
    have hl : a ∈ l := by
      by_contra hn
      exact h ⟨a, Finset.mem_sdiff.mpr ⟨ha, hn⟩⟩
    exact ⟨a, by simp [localDiff, localMargin, attachCost, h, ha, hl]⟩

theorem sharp_boundary_margin {m s : ℕ} (weights : Weights m) (left right : Signature m s)
    (_hLeft : ∀ i, (left i).Nonempty) (hRight : ∀ i, (right i).Nonempty)
    (costLeft costRight : ℤ) :
    IsGreatest { value | ∃ ancestral,
      boundaryCost weights left costLeft ancestral -
        boundaryCost weights right costRight ancestral = value }
      (costLeft - costRight + boundaryMargin weights left right) := by
  have hDiff (a : Fin m → Fin s) :
      boundaryCost weights left costLeft a - boundaryCost weights right costRight a =
        costLeft - costRight + ∑ i, localDiff (weights i) (left i) (right i) (a i) := by
    unfold boundaryCost localDiff
    rw [Finset.sum_sub_distrib]
    ring
  choose a ha using fun i => local_margin_attained (weights i) (left i) (right i) (hRight i)
  refine ⟨⟨a, ?_⟩, ?_⟩
  · rw [hDiff]
    simp only [ha, localMargin, boundaryMargin]
  · rintro _ ⟨b, rfl⟩
    rw [hDiff]
    exact add_le_add_right (Finset.sum_le_sum fun i _ => local_diff_le _ _ _ _) _

theorem two_observed_leaves_force_the_boundary_score {s : ℕ} (possible : Allowed s)
    (observed : Fin s) :
    IsLeast { value | ∃ a, twoExtraLeaves possible observed a = value }
      (attachCost possible observed) := by
  refine ⟨⟨observed, by simp [twoExtraLeaves, unitCost]⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  by_cases h : observed = a
  · subst a
    simp [twoExtraLeaves, unitCost]
  · unfold twoExtraLeaves
    simp only [unitCost, ite_eq_right h]
    unfold attachCost
    split <;> omega

theorem reference_distance_from_shared_count {n : ℕ} (reference candidate : Finset (Finset (Fin n)))
    (hRef : reference.card = n - 3) (hCand : candidate.card = n - 3) :
    splitDistance reference candidate = 2 * (n - 3 - shares reference candidate) := by
  unfold splitDistance shares
  rw [Finset.card_sdiff, Finset.card_sdiff, hRef, hCand, Finset.inter_comm candidate reference]
  omega

end CharacterJoins
