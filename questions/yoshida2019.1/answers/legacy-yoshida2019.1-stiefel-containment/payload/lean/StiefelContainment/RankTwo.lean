import StiefelContainment.FiniteWitness

namespace StiefelContainment

variable {E : Type*} [DecidableEq E]

theorem minorPair_swap (a₀ a₁ b₀ b₁ : ℝ) :
    minorPair a₁ a₀ b₁ b₀ = minorPair a₀ a₁ b₀ b₁ := by
  exact max_comm _ _

theorem minor2_comm (u v : E → ℝ) (i j : E) : minor2 u v j i = minor2 u v i j := by
  exact minorPair_swap _ _ _ _

theorem twoMax_swap_first {a b c : ℝ} (h : TwoMax a b c) : TwoMax b a c := by
  exact ⟨h.2.1, h.1, by simpa only [max_comm] using h.2.2⟩

theorem twoMax_swap_last {a b c : ℝ} (h : TwoMax a b c) : TwoMax a c b := by
  exact ⟨by simpa only [max_comm] using h.1, h.2.2, h.2.1⟩

theorem twoMax_rotate {a b c : ℝ} (h : TwoMax a b c) : TwoMax b c a := by
  exact twoMax_swap_last (twoMax_swap_first h)

theorem twoMax_of_left_le {a b : ℝ} (h : a ≤ b) : TwoMax a b b := by
  exact ⟨by simpa only [max_self] using h, le_max_right _ _, le_max_right _ _⟩

theorem twoMax_add_left_iff (d a b c : ℝ) :
    TwoMax (d + a) (d + b) (d + c) ↔ TwoMax a b c := by
  simp only [TwoMax, ← add_max, add_le_add_iff_left]

/-- A strict low coordinate forces the other two coordinates to coincide. -/
theorem twoMax_others_eq_of_lt {a b c : ℝ} (h : TwoMax a b c) (hab : a < b) :
    b = c := by
  have hcb : c ≤ b := by
    simpa only [max_eq_right hab.le] using h.2.2
  have hbc : b ≤ c := by
    rcases le_max_iff.mp h.2.1 with hba | hbc
    · exact (not_le_of_gt hab hba).elim
    · exact hbc
  exact le_antisymm hbc hcb

theorem twoMax_eq_of_left_strict {a b c : ℝ} (h : TwoMax a b c)
    (hab : a < b) : b = c := twoMax_others_eq_of_lt h hab

/-- Each of the four monomials of the left pairing occurs in one of the two
other pairings.  This is the rank-two tropical Plücker inequality. -/
theorem minor_pair_bound (u v : E → ℝ) (i j k l : E) :
    minor2 u v i j + minor2 u v k l ≤
      max (minor2 u v i k + minor2 u v j l) (minor2 u v i l + minor2 u v j k) := by
  change max (u i + v j) (u j + v i) + max (u k + v l) (u l + v k) ≤ _
  rw [max_add, add_max, add_max]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · apply le_trans ?_ (le_max_right _ _)
    have h₁ : u i + v l ≤ minor2 u v i l := le_max_left _ _
    have h₂ : u k + v j ≤ minor2 u v j k := le_max_right _ _
    linarith
  · apply le_trans ?_ (le_max_left _ _)
    have h₁ : u i + v k ≤ minor2 u v i k := le_max_left _ _
    have h₂ : u l + v j ≤ minor2 u v j l := le_max_right _ _
    linarith
  · apply le_trans ?_ (le_max_left _ _)
    have h₁ : u k + v i ≤ minor2 u v i k := le_max_right _ _
    have h₂ : u j + v l ≤ minor2 u v j l := le_max_left _ _
    linarith
  · apply le_trans ?_ (le_max_right _ _)
    have h₁ : u l + v i ≤ minor2 u v i l := le_max_right _ _
    have h₂ : u j + v k ≤ minor2 u v j k := le_max_left _ _
    linarith

theorem minor_four_point (u v : E → ℝ) (i j k l : E) :
    TwoMax (minor2 u v i j + minor2 u v k l)
      (minor2 u v i k + minor2 u v j l)
      (minor2 u v i l + minor2 u v j k) := by
  refine ⟨minor_pair_bound u v i j k l, ?_, ?_⟩
  · have h := minor_pair_bound u v i k j l
    rw [minor2_comm u v j k] at h
    exact h
  · have h := minor_pair_bound u v i l j k
    rw [minor2_comm u v k l, minor2_comm u v j l] at h
    exact h

theorem line_point_in_space (u v : E → ℝ) (a : E) {B : ℝ}
    (hb : ∀ i j : E, |minor2 u v i j| ≤ B) :
    InStiefelLine u v (linePoint u v a B) := by
  intro i j k hij hik hjk
  have hsmall (x y z : E) :
      minor2 u v y z - (3 * B + 1) ≤ minor2 u v x y + minor2 u v x z := by
    have h₁ := (abs_le.mp (hb y z)).2
    have h₂ := (abs_le.mp (hb x y)).1
    have h₃ := (abs_le.mp (hb x z)).1
    linarith
  by_cases hai : i = a
  · subst i
    have hja : j ≠ a := hij.symm
    have hka : k ≠ a := hik.symm
    simpa only [linePoint, if_pos rfl, ite_true, if_neg hja, if_neg hka, sub_eq_add_neg,
      add_comm] using (twoMax_of_left_le (hsmall a j k))
  by_cases haj : j = a
  · subst j
    have hka : k ≠ a := hjk.symm
    have h := twoMax_swap_first (twoMax_of_left_le (hsmall a i k))
    simpa only [linePoint, if_pos rfl, ite_true, if_neg hai, if_neg hka,
      minor2_comm u v i a, sub_eq_add_neg, add_comm] using h
  by_cases hak : k = a
  · subst k
    have h := twoMax_rotate (twoMax_of_left_le (hsmall a i j))
    simpa only [linePoint, if_pos rfl, ite_true, if_neg hai, if_neg haj,
      minor2_comm u v i a, minor2_comm u v j a, sub_eq_add_neg, add_comm] using h
  · simpa only [linePoint, if_neg hai, if_neg haj, if_neg hak, add_comm]
      using (minor_four_point u v a i j k)

theorem line_containment_iff_equal_minors [Fintype E] {K : Type*}
    (C : K → Triple E) (u v : E → ℝ) :
    (∀ x, InStiefelLine u v x → InTripleSpace C x) ↔
      ∀ t, EqualTripleMinors u v (C t) := by
  constructor
  · intro hc t
    obtain ⟨B, hB, hb⟩ := exists_abs_bound (fun p : E × E ↦ minor2 u v p.1 p.2)
    have hbound : ∀ i j : E, |minor2 u v i j| ≤ B := fun i j ↦ hb (i, j)
    have hlow (i j : E) : -(3 * B + 1) < minor2 u v i j := by
      have := (abs_le.mp (hbound i j)).1
      linarith
    let T := C t
    have hx : SatisfiesTriple T (linePoint u v T.first B) :=
      hc (linePoint u v T.first B) (line_point_in_space u v T.first hbound) t
    have hy : SatisfiesTriple T (linePoint u v T.second B) :=
      hc (linePoint u v T.second B) (line_point_in_space u v T.second hbound) t
    have hx' : TwoMax (-(3 * B + 1)) (minor2 u v T.first T.second)
        (minor2 u v T.first T.third) := by
      simpa only [SatisfiesTriple, linePoint, if_pos rfl, ite_true,
        if_neg T.first_ne_second.symm, if_neg T.first_ne_third.symm] using hx
    have hy' : TwoMax (minor2 u v T.second T.first) (-(3 * B + 1))
        (minor2 u v T.second T.third) := by
      simpa only [SatisfiesTriple, linePoint, if_pos rfl, ite_true,
        if_neg T.first_ne_second, if_neg T.second_ne_third.symm] using hy
    refine ⟨twoMax_eq_of_left_strict hx' (hlow _ _), ?_⟩
    have h := twoMax_eq_of_left_strict (twoMax_swap_first hy') (hlow _ _)
    simpa only [minor2_comm u v T.first T.second] using h
  · intro heq x hx t
    let T := C t
    have h := hx T.first T.second T.third T.first_ne_second T.first_ne_third
      T.second_ne_third
    rcases heq t with ⟨h₁, h₂⟩
    rw [← h₁, ← h₂] at h
    exact (twoMax_add_left_iff _ _ _ _).mp h

end StiefelContainment
