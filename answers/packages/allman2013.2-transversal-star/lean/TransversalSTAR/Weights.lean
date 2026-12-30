module

public import TransversalSTAR.Sampling

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

theorem risk_strict_iff {Ω U : Type*} [Fintype Ω] [Fintype U]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hn : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    projectedRisk p q f μ < sampledRisk p q f μ ↔
    ∃ ω u, 0 < p ω ∧ 0 < q ω u ∧ f ω u ≠ conditionalMean q f ω := by
  let e (ω : Ω) (u : U) := (f ω u - conditionalMean q f ω)^2
  have he (ω : Ω) (u : U) : 0 ≤ e ω u := sq_nonneg _
  have hi (ω : Ω) : 0 ≤ ∑ u, q ω u * e ω u :=
    Finset.sum_nonneg (fun u _ => mul_nonneg (hn ω u) (he ω u))
  rw [risk_decomposition p q f hq μ, lt_add_iff_pos_right]
  unfold residualRisk
  rw [Finset.sum_pos_iff_of_nonneg (fun ω _ => mul_nonneg (hp ω) (hi ω))]
  constructor
  · rintro ⟨ω, _, h⟩
    have ha := pos_of_mul_pos_left h (hi ω)
    have hb := pos_of_mul_pos_right h (hp ω)
    obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun u _ => mul_nonneg (hn ω u) (he ω u))).mp hb
    refine ⟨ω, u, ha, pos_of_mul_pos_left hu (he ω u), ?_⟩
    intro eq
    simp [e, eq] at hu
  · rintro ⟨ω, u, hw, hu, hd⟩
    refine ⟨ω, Finset.mem_univ ω, mul_pos hw ?_⟩
    rw [Finset.sum_pos_iff_of_nonneg (fun v _ => mul_nonneg (hn ω v) (he ω v))]
    exact ⟨u, Finset.mem_univ u, mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))⟩

theorem variance_saving {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (r : Ω → U → τ) (P : τ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hn : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (h : pushforward p q r = P)
    (f : τ → ℝ) (μ : ℝ) :
    let F := fun ω u => f (r ω u)
    let V := meanSquare P f μ
    let R := residualRisk p q F
    0 ≤ R ∧ R ≤ V ∧ meanSquare p (conditionalMean q F) μ = V - R := by
  dsimp only
  let F := fun ω u => f (r ω u)
  have hv : sampledRisk p q F μ = meanSquare P f μ :=
    mean_from_common_restriction_law p q r P h (fun t => (f t - μ)^2)
  have hid := risk_decomposition p q F hq μ
  have hpos : 0 ≤ projectedRisk p q F μ :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))
  change 0 ≤ residualRisk p q F ∧ residualRisk p q F ≤ meanSquare P f μ ∧
    projectedRisk p q F μ = meanSquare P f μ - residualRisk p q F
  have hle := risk_domination p q F hp hn hq μ
  constructor
  · linarith
  constructor <;> linarith

theorem weight_mean {J Ω : Type*} [Fintype J] [Fintype Ω]
    (p : Ω → ℝ) (X : J → Ω → ℝ) (w : J → ℝ) (μ : ℝ)
    (hw : ∑ j, w j = 1) (hx : ∀ j, ∑ ω, p ω * X j ω = μ) :
    ∑ ω, p ω * weightEstimate w X ω = μ := by
  unfold weightEstimate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← weighted_common_mean w (fun j => ∑ ω, p ω * X j ω) μ hw hx]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem weight_risk {J Ω : Type*} [Fintype J] [Fintype Ω]
    (p : Ω → ℝ) (X : J → Ω → ℝ) (w : J → ℝ) (μ V : ℝ) (R : J → ℝ)
    (hw : ∑ j, w j = 1)
    (hm : ∀ i j, i ≠ j → (∑ ω, p ω * ((X i ω - μ) * (X j ω - μ))) = 0)
    (hv : ∀ j, meanSquare p (X j) μ = V - R j) :
    meanSquare p (weightEstimate w X) μ = weightRisk w V R := by
  classical
  have center (ω : Ω) : weightEstimate w X ω - μ = ∑ j, w j * (X j ω - μ) := by
    simp only [weightEstimate, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  unfold meanSquare weightRisk
  simp_rw [center, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [← hv i, meanSquare, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  · intro j _ hji
    calc
      _ = w i * w j * ∑ ω, p ω * ((X i ω - μ) * (X j ω - μ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        ring
      _ = 0 := by rw [hm i j hji.symm, mul_zero]
  · simp

theorem equal_normalized (J : Type*) [Fintype J] [Nonempty J] :
    (∑ _j : J, equalShare J) = 1 := by
  have h : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [equalShare, h]

theorem weight_squares {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (hw : ∑ j, w j = 1) :
    (∑ j, w j ^ 2) = equalShare J + ∑ j, (w j - equalShare J)^2 := by
  have hu := equal_normalized J
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hw, pow_two, hu]
  ring

theorem weight_identity {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : J → ℝ) (hw : ∑ j, w j = 1) :
    weightRisk w V R = equalShare J * V + (∑ j, (w j - equalShare J)^2) * V -
      ∑ j, w j ^ 2 * R j := by
  unfold weightRisk
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_squares w hw, add_mul]

theorem robust_risk {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V) :
    (∀ R : J → ℝ, (∀ j, 0 ≤ R j ∧ R j ≤ V) → weightRisk w V R ≤ equalShare J * V) ↔
      ∀ j, w j = equalShare J := by
  constructor
  · intro h i
    have hz := h (fun _ => 0) (fun _ => ⟨le_rfl, hV.le⟩)
    rw [weight_identity w V _ hw] at hz
    simp only [mul_zero, Finset.sum_const_zero, sub_zero, add_le_iff_nonpos_right] at hz
    by_contra hi
    have hpos : 0 < ∑ j, (w j - equalShare J)^2 := by
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)]
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
    exact (not_lt_of_ge hz) (mul_pos hpos hV)
  · intro h R hR
    rw [weight_identity w V R hw]
    have hpos : 0 ≤ ∑ j, w j ^ 2 * R j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (hR j).1)
    simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_mul, add_zero] at *
    exact sub_le_self _ hpos

theorem no_downweight {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : J → ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V)
    (hR : ∀ j, 0 ≤ R j) (hsmall : ∀ j, 0 < R j → |w j| ≤ equalShare J)
    (hne : ∃ j, w j ≠ equalShare J) :
    weightRisk (fun _ => equalShare J) V R < weightRisk w V R := by
  rw [weight_identity w V R hw, weight_identity _ V R (equal_normalized J)]
  have hs : 0 < ∑ j, (w j - equalShare J)^2 := by
    obtain ⟨j, hj⟩ := hne
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
  have hle : (∑ j, w j^2 * R j) ≤ ∑ j, equalShare J^2 * R j := by
    refine Finset.sum_le_sum ?_
    intro j _
    rcases (hR j).eq_or_lt with he | h
    · simp [← he]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hsmall j h).trans (le_abs_self _))) h.le
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_mul, add_zero]
  linarith [mul_pos hs hV]

theorem oracle_weights (K V R : ℝ) (hK : 0 < K) (hV : 0 < V) (hr : 0 ≤ R) (hR : R ≤ V) :
    1/(K+1) ≤ oracleShare K V R ∧ oracleShare K V R ≤ 1 ∧
    ∀ w, oneRisk K V R w = oneRisk K V R (oracleShare K V R) +
      (((K+1)*V - K*R)/K) * (w - oracleShare K V R)^2 := by
  have hvd : V ≤ (K+1)*V - K*R := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hR)]
  have hd := lt_of_lt_of_le hV hvd
  unfold oracleShare
  refine ⟨?_, (div_le_one hd).mpr hvd, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_nonneg hK.le hr]
  intro w
  unfold oneRisk
  let z := V / ((K+1)*V - K*R)
  have hzero : z * ((K+1)*V-K*R) - V = 0 := sub_eq_zero.mpr (div_mul_cancel₀ V hd.ne')
  generalize hz : V / ((K+1)*V - K*R) = y
  rw [← add_zero ((1-y)^2 * V / K + y^2 * (V - R) +
    (((K+1)*V - K*R)/K) * (w - y)^2)]
  rw [← show (2 * (w - y) / K) * (y * ((K+1)*V - K*R) - V) = 0 by
    rw [← hz, hzero, mul_zero]]
  field_simp
  ring

end TransversalSTAR
