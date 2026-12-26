import PAMTraps.Defs

namespace PAMTraps

open scoped BigOperators

theorem card_leaves {k : ℕ} (s : Selection k) : (leaves s).card = size s := by
  cases h : s.anchor <;> simp [leaves, anchorSet, size, h, Nat.add_assoc]

theorem mem_leaves {k : ℕ} (s : Selection k) (x : Leaf k) :
    x ∈ leaves s ↔ Selected s x := by
  cases x with
  | inl u =>
    cases u
    cases h : s.anchor <;> simp [leaves, anchorSet, Selected, h]
  | inr x =>
    cases x <;> simp [leaves, Selected]

theorem radius_pos {k : ℕ} (x : Leaf k) : 0 < radius k x := by
  cases x with
  | inl u => norm_num [radius]
  | inr x =>
    cases x with
    | inl i => dsimp [radius]; positivity
    | inr i => norm_num [radius]

theorem dist_nonneg {k : ℕ} (x y : Leaf k) : 0 ≤ dist k x y := by
  unfold dist
  split_ifs <;> linarith [radius_pos x, radius_pos y]

theorem dist_eq_zero_iff {k : ℕ} (x y : Leaf k) : dist k x y = 0 ↔ x = y := by
  by_cases h : x = y
  · simp [dist, h]
  · simp only [dist, if_neg h]
    constructor
    · intro he; have := radius_pos x; have := radius_pos y; linarith
    · exact fun h' => (h h').elim

theorem dist_symm {k : ℕ} (x y : Leaf k) : dist k x y = dist k y x := by
  by_cases h : x = y
  · subst y; rfl
  · simp [dist, h, Ne.symm h, add_comm]

theorem dist_triangle {k : ℕ} (x y z : Leaf k) :
    dist k x z ≤ dist k x y + dist k y z := by
  by_cases hxy : x = y
  · subst y; simp [dist]
  by_cases hyz : y = z
  · subst z; simp [dist]
  by_cases hxz : x = z
  · subst z; simpa [dist] using add_nonneg (dist_nonneg x y) (dist_nonneg y x)
  · simp only [dist, if_neg hxy, if_neg hyz, if_neg hxz]
    linarith [radius_pos y]

theorem mediums_nonempty_of_no_anchor {k : ℕ} (s : Selection k)
    (hk : 1 ≤ k) (hf : Feasible s) (ha : s.anchor = false) : s.mediums.Nonempty := by
  have hl : s.longs.card ≤ k - 1 := by
    simpa using Finset.card_le_univ s.longs
  have he : s.longs.card + s.mediums.card = k := by
    simpa [Feasible, size, ha] using hf
  apply Finset.card_pos.mp
  omega

theorem selected_radius_ge {k : ℕ} (s : Selection k) (hk : 1 ≤ k)
    (y : Leaf k) (hy : Selected s y) : minRadius s ≤ radius k y := by
  cases y with
  | inl u => simp [Selected] at hy; simp [minRadius, radius, hy]
  | inr y =>
    cases y with
    | inl i =>
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      cases ha : s.anchor <;> simp [minRadius, radius, ha] <;> linarith
    | inr i => cases ha : s.anchor <;> norm_num [minRadius, radius, ha]

theorem minRadius_attained {k : ℕ} (s : Selection k) (hk : 1 ≤ k)
    (hf : Feasible s) : ∃ y : Leaf k, Selected s y ∧ radius k y = minRadius s := by
  cases ha : s.anchor with
  | true => exact ⟨.inl (), by simp [Selected, ha], by simp [radius, minRadius, ha]⟩
  | false =>
    obtain ⟨j, hj⟩ := mediums_nonempty_of_no_anchor s hk hf ha
    exact ⟨.inr (.inr j), hj, by simp [radius, minRadius, ha]⟩

/-- The explicit nearest-distance expression is a minimum, with a selected witnessing leaf. -/
theorem nearest_isLeast {k : ℕ} (s : Selection k) (hk : 1 ≤ k)
    (hf : Feasible s) (x : Leaf k) :
    IsLeast {r : ℝ | ∃ y, Selected s y ∧ dist k x y = r} (nearest s x) := by
  by_cases hx : Selected s x
  · constructor
    · exact ⟨x, hx, by simp [dist, nearest, hx]⟩
    · intro r hr
      obtain ⟨y, hy, rfl⟩ := hr
      simpa [nearest, hx] using dist_nonneg x y
  · obtain ⟨y, hy, hrad⟩ := minRadius_attained s hk hf
    have hxy : x ≠ y := by intro he; subst y; exact hx hy
    constructor
    · exact ⟨y, hy, by simp [dist, nearest, hx, hxy, hrad]⟩
    · intro r hr
      obtain ⟨z, hz, rfl⟩ := hr
      have hxz : x ≠ z := by intro he; subst z; exact hx hz
      simp only [nearest, if_neg hx, dist, if_neg hxz]
      exact add_le_add_left (selected_radius_ge s hk z hz) _

theorem exchanges_bad {k : ℕ} (s : Selection k) : exchanges (bad k) s = s.mediums.card := by
  have he : leaves s \ leaves (bad k) =
      (∅ : Finset Unit).disjSum ((∅ : Finset (Fin (k - 1))).disjSum s.mediums) := by
    ext x
    cases x with
    | inl u => cases u; cases ha : s.anchor <;> simp [leaves, bad, anchorSet, ha]
    | inr x => cases x <;> simp [leaves, bad]
  simp [exchanges, he]

end PAMTraps
