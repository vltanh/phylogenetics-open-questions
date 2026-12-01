import BinaryPhase.Defs

/-!
Algebraic region invariants for the binary no-common-mechanism threshold.
Source-reviewed UNCOMPILED draft: no kernel verification is claimed.
-/
namespace BinaryPhase

lemma mix0_nonnegative {p A B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ mix0 p A B := by
  unfold mix0
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hA) (mul_nonneg hp0 hB)

lemma mix1_nonnegative {p A B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ mix1 p A B := by
  unfold mix1
  exact add_nonneg (mul_nonneg hp0 hA) (mul_nonneg (sub_nonneg.mpr hp1) hB)

lemma mix_sum (p A B : ℝ) : mix0 p A B + mix1 p A B = A+B := by
  unfold mix0 mix1
  ring

lemma mix0_le_of_le {p A B M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : A ≤ M) (hB : B ≤ M) : mix0 p A B ≤ M := by
  have h₁ := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hp1)
  have h₂ := mul_le_mul_of_nonneg_left hB hp0
  unfold mix0
  nlinarith

lemma mix1_le_of_le {p A B M : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : A ≤ M) (hB : B ≤ M) : mix1 p A B ≤ M := by
  have h₁ := mul_le_mul_of_nonneg_left hA hp0
  have h₂ := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hp1)
  unfold mix1
  nlinarith

/-- An affine function on [0,u] is bounded by its endpoint bounds; no division
or strict positivity of u is needed for this interpolation step. -/
lemma mix1_le_from_endpoints {u p A B M : ℝ}
    (hp0 : 0 ≤ p) (hpu : p ≤ u) (hB : B ≤ M)
    (hU : mix1 u A B ≤ M) : mix1 p A B ≤ M := by
  by_cases hAB : A ≤ B
  · have hprod := mul_nonneg hp0 (sub_nonneg.mpr hAB)
    unfold mix1
    nlinarith
  · have hBA : B ≤ A := le_of_lt (lt_of_not_ge hAB)
    have hprod := mul_nonneg (sub_nonneg.mpr hpu) (sub_nonneg.mpr hBA)
    unfold mix1 at hU ⊢
    nlinarith

/-- Two identical singleton Fitch regions remain in that singleton region. -/
theorem zero_zero {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : ZeroRegion u X Y) :
    ZeroRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  rcases hu with ⟨hu0, huhalf, hcap⟩
  rcases hxy with ⟨hx0, hy0, hsum, hyu⟩
  rcases hXY with ⟨hX0, hY0, hSum, hYu⟩
  have hu1 : u ≤ 1 := by linarith
  have hp1 : p ≤ 1 := le_trans hpu hu1
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hX1 : X ≤ 1 := by linarith
  have hY1 : Y ≤ 1 := by linarith
  have hA0 : 0 ≤ x*X := mul_nonneg hx0 hX0
  have hB0 : 0 ≤ y*Y := mul_nonneg hy0 hY0
  have hAx : x*X ≤ x := by simpa using mul_le_mul_of_nonneg_left hX1 hx0
  have hBy : y*Y ≤ y := by simpa using mul_le_mul_of_nonneg_left hY1 hy0
  have hBu : y*Y ≤ u := le_trans hBy hyu
  have hprod : x*X ≤ (1-y)*(1-Y) := by
    calc
      x*X ≤ (1-y)*X := mul_le_mul_of_nonneg_right (by linarith) hX0
      _ ≤ (1-y)*(1-Y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hprod (le_of_lt hu0)
  have hYY : y*Y ≤ u*y := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hYu hy0
  have hUY : 0 ≤ u*Y := mul_nonneg (le_of_lt hu0) hY0
  have hEnd : mix1 u (x*X) (y*Y) ≤ u := by
    unfold mix1
    nlinarith
  refine ⟨mix0_nonnegative hp0 hp1 hA0 hB0,
    mix1_nonnegative hp0 hp1 hA0 hB0, ?_,
    mix1_le_from_endpoints hp0 hpu hBu hEnd⟩
  rw [mix_sum]
  linarith

/-- The sharp cap condition enters exactly in the singleton/tie merge. -/
theorem zero_tie {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : TieRegion u X Y) :
    ZeroRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  rcases hu with ⟨hu0, huhalf, hcap⟩
  rcases hxy with ⟨hx0, hy0, hsum, hyu⟩
  rcases hXY with ⟨hX0, hY0, hX1, hY1, hSum⟩
  have hu1 : u ≤ 1 := by linarith
  have hp1 : p ≤ 1 := le_trans hpu hu1
  have ha0 : 0 ≤ 1-u := sub_nonneg.mpr hu1
  have hA0 : 0 ≤ x*X := mul_nonneg hx0 hX0
  have hB0 : 0 ≤ y*Y := mul_nonneg hy0 hY0
  have hAx : x*X ≤ x := by simpa using mul_le_mul_of_nonneg_left hX1 hx0
  have hBy : y*Y ≤ y := by simpa using mul_le_mul_of_nonneg_left hY1 hy0
  have hBu : y*Y ≤ u := le_trans hBy hyu
  have hband : (1-u)*(X+Y) ≤ 1 := by
    calc
      (1-u)*(X+Y) ≤ (1-u)*(2*(1-u)) := mul_le_mul_of_nonneg_left hSum ha0
      _ ≤ 1 := by nlinarith
  have hfirst : 0 ≤ (u-y)*(1-X) :=
    mul_nonneg (sub_nonneg.mpr hyu) (sub_nonneg.mpr hX1)
  have hsecond : 0 ≤ y*(1-(1-u)*(X+Y)) :=
    mul_nonneg hy0 (sub_nonneg.mpr hband)
  have hxscaled : u*(x*X) ≤ u*((1-y)*X) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hu0)
    exact mul_le_mul_of_nonneg_right (by linarith) hX0
  have hEnd : mix1 u (x*X) (y*Y) ≤ u := by
    unfold mix1
    nlinarith
  refine ⟨mix0_nonnegative hp0 hp1 hA0 hB0,
    mix1_nonnegative hp0 hp1 hA0 hB0, ?_,
    mix1_le_from_endpoints hp0 hpu hBu hEnd⟩
  rw [mix_sum]
  linarith

/-- Opposite singleton regions add one Fitch step; division by u is the
corresponding parsimony normalization. -/
theorem zero_one {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : OneRegion u X Y) :
    TieRegion u (mix0 p (x*X) (y*Y) / u) (mix1 p (x*X) (y*Y) / u) := by
  rcases hu with ⟨hu0, huhalf, hcap⟩
  rcases hxy with ⟨hx0, hy0, hsum, hyu⟩
  change ZeroRegion u Y X at hXY
  rcases hXY with ⟨hY0, hX0, hSum, hXu⟩
  have hu1 : u ≤ 1 := by linarith
  have hp1 : p ≤ 1 := le_trans hpu hu1
  have hx1 : x ≤ 1 := by linarith
  have hY1 : Y ≤ 1 := by linarith
  have hA0 : 0 ≤ x*X := mul_nonneg hx0 hX0
  have hB0 : 0 ≤ y*Y := mul_nonneg hy0 hY0
  have hAX : x*X ≤ X := by simpa using mul_le_mul_of_nonneg_right hx1 hX0
  have hBy : y*Y ≤ y := by simpa using mul_le_mul_of_nonneg_left hY1 hy0
  have hAu : x*X ≤ u := le_trans hAX hXu
  have hBu : y*Y ≤ u := le_trans hBy hyu
  have hMix0 := mix0_le_of_le hp0 hp1 hAu hBu
  have hMix1 := mix1_le_of_le hp0 hp1 hAu hBu
  have hpair : x*X+y*Y ≤ y+X-2*y*X := by
    have hxprod := mul_le_mul_of_nonneg_right (show x ≤ 1-y by linarith) hX0
    have hYprod := mul_le_mul_of_nonneg_left (show Y ≤ 1-X by linarith) hy0
    nlinarith
  have hfirst : 0 ≤ (u-y)*(1-2*u) :=
    mul_nonneg (sub_nonneg.mpr hyu) (by linarith)
  have hsecond : 0 ≤ (u-X)*(1-2*y) :=
    mul_nonneg (sub_nonneg.mpr hXu) (by linarith)
  have hpairBound : x*X+y*Y ≤ 2*u*(1-u) := by nlinarith
  refine ⟨div_nonneg (mix0_nonnegative hp0 hp1 hA0 hB0) (le_of_lt hu0),
    div_nonneg (mix1_nonnegative hp0 hp1 hA0 hB0) (le_of_lt hu0), ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hu0).2
    simpa using hMix0
  · apply (div_le_iff₀ hu0).2
    simpa using hMix1
  · rw [← add_div, mix_sum]
    apply (div_le_iff₀ hu0).2
    nlinarith

/-- Two tie regions remain in the tie region without an extra Fitch step. -/
theorem tie_tie {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : TieRegion u x y) (hXY : TieRegion u X Y) :
    TieRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  rcases hu with ⟨hu0, huhalf, hcap⟩
  rcases hxy with ⟨hx0, hy0, hx1, hy1, hsum⟩
  rcases hXY with ⟨hX0, hY0, hX1, hY1, hSum⟩
  have hu1 : u ≤ 1 := by linarith
  have hp1 : p ≤ 1 := le_trans hpu hu1
  have hA0 : 0 ≤ x*X := mul_nonneg hx0 hX0
  have hB0 : 0 ≤ y*Y := mul_nonneg hy0 hY0
  have hAx : x*X ≤ x := by simpa using mul_le_mul_of_nonneg_left hX1 hx0
  have hBy : y*Y ≤ y := by simpa using mul_le_mul_of_nonneg_left hY1 hy0
  refine ⟨mix0_nonnegative hp0 hp1 hA0 hB0,
    mix1_nonnegative hp0 hp1 hA0 hB0,
    mix0_le_of_le hp0 hp1 (le_trans hAx hx1) (le_trans hBy hy1),
    mix1_le_of_le hp0 hp1 (le_trans hAx hx1) (le_trans hBy hy1), ?_⟩
  rw [mix_sum]
  linarith

end BinaryPhase
