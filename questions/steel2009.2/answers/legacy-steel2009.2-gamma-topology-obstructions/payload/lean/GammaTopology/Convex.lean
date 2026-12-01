import GammaTopology.Defs

namespace GammaTopology

/-- Strict convexity orders the two diagonals of every positive additive rectangle. -/
theorem rectangle_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a < b) (hcd : c < d) :
    f (a + d) + f (b + c) < f (a + c) + f (b + d) := by
  have h₁ := hf.secant_strict_mono_aux1
    (show a + c ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
    (show b + d ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
    (show a + c < a + d by linarith) (show a + d < b + d by linarith)
  have h₂ := hf.secant_strict_mono_aux1
    (show a + c ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
    (show b + d ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
    (show a + c < b + c by linarith) (show b + c < b + d by linarith)
  by_contra h
  have hz : 0 ≤ (b + d - (a + c)) *
      (f (a + d) + f (b + c) - (f (a + c) + f (b + d))) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The equality case in the additive rectangle has no hidden cancellation. -/
theorem rectangle_eq_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    f (a + c) + f (b + d) = f (a + d) + f (b + c) ↔ a = b ∨ c = d := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    rcases lt_or_gt_of_ne hn.1 with hab | hba
    · rcases lt_or_gt_of_ne hn.2 with hcd | hdc
      · have := rectangle_lt hf ha hb hc hd hab hcd; linarith
      · have := rectangle_lt hf ha hb hd hc hab hdc; linarith
    · rcases lt_or_gt_of_ne hn.2 with hcd | hdc
      · have := rectangle_lt hf hb ha hc hd hba hcd; linarith
      · have := rectangle_lt hf hb ha hd hc hba hdc; linarith
  · rintro (rfl | rfl) <;> ring

/-- A strict reverse rectangle inequality determines the opposite order of its sides. -/
theorem rectangle_reverse_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    f (a + c) + f (b + d) < f (a + d) + f (b + c) ↔
      (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · left; refine ⟨hab, ?_⟩
      by_contra hdc
      rcases lt_or_eq_of_le (le_of_not_gt hdc) with hcd | rfl
      · have := rectangle_lt hf ha hb hc hd hab hcd; linarith
      · linarith
    · linarith
    · right; refine ⟨hba, ?_⟩
      by_contra hcd
      rcases lt_or_eq_of_le (le_of_not_gt hcd) with hdc | rfl
      · have := rectangle_lt hf hb ha hd hc hba hdc; linarith
      · linarith
  · rintro (⟨hab, hdc⟩ | ⟨hba, hcd⟩)
    · exact rectangle_lt hf ha hb hd hc hab hdc
    · simpa only [add_comm] using rectangle_lt hf hb ha hc hd hba hcd

/-- A larger sum and a larger maximum strictly increase the convex two-point sum. -/
theorem weak_majorization {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici 0) f)
    (hm : StrictMonoOn f (Set.Ici 0)) {u v w z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (hs : u + v < w + z) (huz : u < z) (hvz : v < z) :
    f u + f v < f w + f z := by
  by_cases huw : u ≤ w
  · have h₁ : f u ≤ f w := hm.monotoneOn (by exact hu.le) (by exact hw.le) huw
    have h₂ : f v < f z := hm (by exact hv.le) (by exact hz.le) hvz
    linarith
  by_cases hvw : v ≤ w
  · have h₁ : f v ≤ f w := hm.monotoneOn (by exact hv.le) (by exact hw.le) hvw
    have h₂ : f u < f z := hm (by exact hu.le) (by exact hz.le) huz
    linarith
  have hwu : w < u := lt_of_not_ge huw
  have hwv : w < v := lt_of_not_ge hvw
  have h₁ := hf.secant_strict_mono_aux1 (show w ∈ Set.Ici (0 : ℝ) from hw.le)
    (show z ∈ Set.Ici (0 : ℝ) from hz.le) hwu huz
  have h₂ := hf.secant_strict_mono_aux1 (show w ∈ Set.Ici (0 : ℝ) from hw.le)
    (show z ∈ Set.Ici (0 : ℝ) from hz.le) hwv hvz
  have hmono : f w < f z := hm hw.le hz.le (lt_trans hwu huz)
  have hprod : 0 < (w + z - (u + v)) * (f z - f w) :=
    mul_pos (by linarith) (by linarith)
  by_contra h
  have hprod₂ : 0 ≤ (z - w) * (f u + f v - (f w + f z)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end GammaTopology
