import StarVariance.Defs

namespace StarVariance

/-- Expectation on an actual finite weighted sample space. -/
def expect {Ω : Type*} [Fintype Ω] (w f : Ω → ℚ) : ℚ := ∑ ω, w ω * f ω

theorem expect_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (f : I → Ω → ℚ) :
    expect w (fun ω => ∑ i, f i ω) = ∑ i, expect w (f i) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℚ) :
    expect w (fun ω => f ω + g ω) = expect w f + expect w g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_smul {Ω : Type*} [Fintype Ω] (w f : Ω → ℚ) (c : ℚ) :
    expect w (fun ω => c*f ω) = c*expect w f := by
  unfold expect
  calc
    (∑ ω, w ω*(c*f ω)) = ∑ ω, c*(w ω*f ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = c*(∑ ω, w ω*f ω) := by rw [Finset.mul_sum]

theorem expect_const {Ω : Type*} [Fintype Ω] (w : Ω → ℚ)
    (hw : (∑ ω, w ω) = 1) (c : ℚ) : expect w (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, hw, one_mul]

theorem expect_center_square {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℚ) (hw : (∑ ω, w ω) = 1) (c : ℚ) :
    expect w (fun ω => (X ω-c)^2) =
      expect w (fun ω => (X ω)^2) - 2*c*expect w X + c^2 := by
  have h : (fun ω => (X ω-c)^2) =
      (fun ω => (X ω)^2 + (-2*c)*X ω + c^2) := by funext ω; ring
  rw [h, expect_add, expect_add, expect_smul, expect_const w hw]
  ring

/-- The actual first moment of the sum of a finite family of indicators. -/
theorem indicator_sum_mean {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p : ℚ)
    (hmean : ∀ i, expect w (Y i) = p) :
    expect w (fun ω => ∑ i, Y i ω) = (Fintype.card I : ℚ)*p := by
  rw [expect_sum]
  simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Actual second moment. The row hypothesis records all off-diagonal joint
    moments; in the star application its three classes are overlap <=1, 2, 3. -/
theorem indicator_sum_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i) = p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => (∑ i, Y i ω)^2) =
      (Fintype.card I : ℚ) *
        (p + ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) := by
  have hsq (ω : Ω) : (∑ i, Y i ω)^2 = ∑ i, ∑ j, Y i ω*Y j ω := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hdiag (i : I) : expect w (fun ω => Y i ω*Y i ω) = p := by
    have hfun : (fun ω => Y i ω*Y i ω) = Y i := by
      funext ω
      simpa only [pow_two] using hindicator i ω
    rw [hfun, hmean]
  have hall (i : I) : (∑ j, expect w (fun ω => Y i ω*Y j ω)) =
      p + ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2) := by
    have hsplit : (∑ j, expect w (fun ω => Y i ω*Y j ω)) =
        expect w (fun ω => Y i ω*Y i ω) +
          ∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω) := by
      calc
        _ = ∑ j, ((if j=i then expect w (fun ω => Y i ω*Y i ω) else 0) +
              (if j=i then 0 else expect w (fun ω => Y i ω*Y j ω))) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : j=i
          · subst j; simp
          · simp [h]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [hsplit, hdiag, hrow]
    ring
  calc
    _ = expect w (fun ω => ∑ i, ∑ j, Y i ω*Y j ω) := by
      congr 1
      funext ω
      exact hsq ω
    _ = ∑ i, ∑ j, expect w (fun ω => Y i ω*Y j ω) := by
      rw [expect_sum]
      simp_rw [expect_sum]
    _ = _ := by simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Theorem 4: variance derived from actual finite-probability indicators. -/
theorem finite_indicator_variance {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*p)^2) =
      (Fintype.card I : ℚ)*varianceNumerator c2 c3 p b2 b3 := by
  rw [expect_center_square w _ hw,
      indicator_sum_mean w Y p hmean,
      indicator_sum_second w Y p c2 c3 b2 b3 hindicator hmean hrow]
  unfold varianceNumerator
  ring

/-- α-centred second moment, including the exact finite-locus bias term. -/
theorem finite_indicator_biased_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 α : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*α)^2) =
      (Fintype.card I : ℚ) * (varianceNumerator c2 c3 p b2 b3 +
        (Fintype.card I : ℚ)*(p-α)^2) := by
  rw [expect_center_square w _ hw,
      indicator_sum_mean w Y p hmean,
      indicator_sum_second w Y p c2 c3 b2 b3 hindicator hmean hrow]
  unfold varianceNumerator
  ring

end StarVariance
