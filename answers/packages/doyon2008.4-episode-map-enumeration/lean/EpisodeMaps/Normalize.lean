import EpisodeMaps.Defs

namespace EpisodeMaps
section Bounds
variable {D S : Type*} [Preorder D] [CompleteLattice S]

-- Lemma 1(a).
theorem self_le_lowerHull (lower : D → S) (v : D) : lower v ≤ lowerHull lower v := by
  exact le_iSup_of_le ⟨v, le_rfl⟩ le_rfl

theorem upperHull_le_self (upper : D → S) (v : D) : upperHull upper v ≤ upper v := by
  exact iInf_le_of_le ⟨v, le_rfl⟩ le_rfl

-- Lemma 1(b).
theorem lowerHull_monotone (lower : D → S) : Monotone (lowerHull lower) := by
  intro v w hvw
  apply iSup_le
  intro z
  exact le_iSup_of_le ⟨z.1, le_trans z.2 hvw⟩ le_rfl

theorem upperHull_monotone (upper : D → S) : Monotone (upperHull upper) := by
  intro v w hvw
  apply le_iInf
  intro z
  exact iInf_le_of_le ⟨z.1, le_trans hvw z.2⟩ le_rfl

-- Lemma 1(c).
theorem lowerHull_le_of_monotone (lower f : D → S) (hf : Monotone f)
    (hl : ∀ v, lower v ≤ f v) (v : D) : lowerHull lower v ≤ f v := by
  apply iSup_le
  intro w
  exact le_trans (hl w.1) (hf w.2)

theorem le_upperHull_of_monotone (upper f : D → S) (hf : Monotone f)
    (hu : ∀ v, f v ≤ upper v) (v : D) : f v ≤ upperHull upper v := by
  apply le_iInf
  intro w
  exact le_trans (hf w.2) (hu w.1)

-- Theorem 2. The complete set of feasible maps is unchanged.
theorem feasible_normalize_iff (lower upper f : D → S) :
    Feasible (lowerHull lower) (upperHull upper) f ↔ Feasible lower upper f := by
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨hm, fun v => ⟨?_, ?_⟩⟩
    · exact le_trans (self_le_lowerHull lower v) (hb v).1
    · exact le_trans (hb v).2 (upperHull_le_self upper v)
  · rintro ⟨hm, hb⟩
    refine ⟨hm, fun v => ⟨?_, ?_⟩⟩
    · exact lowerHull_le_of_monotone lower f hm (fun x => (hb x).1) v
    · exact le_upperHull_of_monotone upper f hm (fun x => (hb x).2) v

-- Theorem 3(a). Infeasibility always has an ancestor/lower-bound witness.
theorem feasible_iff_pairwise (lower upper : D → S) :
    (∃ f, Feasible lower upper f) ↔ ∀ d a, d ≤ a → lower d ≤ upper a := by
  constructor
  · rintro ⟨f, hm, hb⟩ d a hda
    exact le_trans (hb d).1 (le_trans (hm hda) (hb a).2)
  · intro hp
    refine ⟨lowerHull lower, lowerHull_monotone lower, fun v => ⟨?_, ?_⟩⟩
    · exact self_le_lowerHull lower v
    · apply iSup_le
      intro w
      exact hp w.1 v w.2

-- Theorem 3(b). Feasibility is equivalent to nonempty normalized intervals.
theorem feasible_iff_hulls (lower upper : D → S) :
    (∃ f, Feasible lower upper f) ↔ ∀ v, lowerHull lower v ≤ upperHull upper v := by
  constructor
  · rintro ⟨f, hf⟩ v
    have hn := (feasible_normalize_iff lower upper f).mpr hf
    exact le_trans (hn.2 v).1 (hn.2 v).2
  · intro h
    refine ⟨lowerHull lower, lowerHull_monotone lower, fun v => ⟨?_, ?_⟩⟩
    · exact self_le_lowerHull lower v
    · exact le_trans (h v) (upperHull_le_self upper v)

end Bounds

section Pins
variable {D S : Type*} [Preorder D] [DecidableEq D] [CompleteLattice S]

-- Lemma 4. Pinning retains exactly the requested partial assignment.
theorem feasible_pinned_iff (lower upper a f : D → S) (p : Finset D)
    (ha : ∀ v ∈ p, lower v ≤ a v ∧ a v ≤ upper v) :
    Feasible (pinned lower a p) (pinned upper a p) f ↔
      Feasible lower upper f ∧ Pins p a f := by
  constructor
  · rintro ⟨hm, hb⟩
    constructor
    · refine ⟨hm, fun v => ?_⟩
      by_cases hv : v ∈ p
      · have h := hb v
        simp only [pinned, if_pos hv] at h
        have he : f v = a v := le_antisymm h.2 h.1
        simpa only [he] using ha v hv
      · simpa only [pinned, if_neg hv] using hb v
    · intro v hv
      have h := hb v
      simp only [pinned, if_pos hv] at h
      exact le_antisymm h.2 h.1
  · rintro ⟨⟨hm, hb⟩, hp⟩
    refine ⟨hm, fun v => ?_⟩
    by_cases hv : v ∈ p
    · simp only [pinned, if_pos hv, hp v hv, le_refl, and_self]
    · simpa only [pinned, if_neg hv] using hb v

-- Theorem 5. This is the budget-preserving oracle bridge, with score arbitrary.
theorem normalized_pinned_budget_iff (lower upper a f : D → S) (p : Finset D)
    (score : (D → S) → ℕ) (budget : ℕ)
    (ha : ∀ v ∈ p, lower v ≤ a v ∧ a v ≤ upper v) :
    (Feasible (lowerHull (pinned lower a p)) (upperHull (pinned upper a p)) f ∧
      score f ≤ budget) ↔
    (Feasible lower upper f ∧ Pins p a f ∧ score f ≤ budget) := by
  rw [feasible_normalize_iff, feasible_pinned_iff lower upper a f p ha]
  exact and_assoc

end Pins
end EpisodeMaps
