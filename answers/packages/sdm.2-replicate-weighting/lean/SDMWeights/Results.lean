import SDMWeights.Defs

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SDMWeights

noncomputable section

theorem covariance_in_span {m r b l : ℕ} (C : M r m) (B : M m b)
    (Sigma : M m m) (U : M m l) (K : M l l)
    (_hSigma : pd Sigma) (_hK : psd K) (hC : profiles C B)
    (hU : ∀ j, ∃ a : V b, B.mulVec a = fun i => U i j) :
    C * (Sigma + U * K * U.transpose) * C.transpose = C * Sigma * C.transpose := by
  have vanish : C * U = 0 := by
    ext i j
    have h := congrFun ((hC.2 _).mpr (hU j)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, vanish]
  simp

theorem two_source_population_solution (s t v1 v2 : ℝ)
    (hs : 0 < s) (ht : 0 < t) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) :
    let x := 1 + t * (v2 - v1) / (4 * s + t * (v1 + v2))
    let Qloss := fun u : ℝ => s * (2 * u - 2)^2 + t * (v1 * u^2 + v2 * (2 - u)^2)
    0 < x ∧ x < 2 ∧ (x = 1 ↔ v1 = v2) ∧ ∀ u, u ≠ x → Qloss x < Qloss u := by
  let d := 4 * s + t * (v1 + v2)
  let x := 1 + t * (v2 - v1) / d
  have hd : 0 < d := by dsimp [d]; positivity
  have normal : x * d = 4 * s + 2 * t * v2 := by
    dsimp [x]
    field_simp
    dsimp [d]
    ring
  have normal' : (2 - x) * d = 4 * s + 2 * t * v1 := by
    dsimp [d] at normal ⊢
    linear_combination -normal
  have hp : 0 < x := by
    exact (mul_pos_iff_of_pos_right hd).mp (normal ▸ by positivity)
  have hlt : x < 2 := by
    apply sub_pos.mp
    exact (mul_pos_iff_of_pos_right hd).mp (normal' ▸ by positivity)
  change 0 < x ∧ x < 2 ∧ (x = 1 ↔ v1 = v2) ∧ _
  refine ⟨hp, hlt, ?_, ?_⟩
  · constructor
    · intro hx
      rw [hx, one_mul] at normal
      have hzero : t * (v1 - v2) = 0 := by dsimp [d] at normal; nlinarith only [normal]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ht.ne')
    · intro eq
      simp [x, eq]
  · intro u hu
    have lossGap :
        (s * (2*u-2)^2 + t*(v1*u^2+v2*(2-u)^2)) -
        (s * (2*x-2)^2 + t*(v1*x^2+v2*(2-x)^2)) = d * (u-x)^2 := by
      dsimp [d] at normal ⊢
      linear_combination 2 * (u-x) * normal
    have positiveGap : 0 < d * (u-x)^2 := mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))
    change s * (2*x-2)^2 + t*(v1*x^2+v2*(2-x)^2) < s * (2*u-2)^2 + t*(v1*u^2+v2*(2-u)^2)
    linarith only [positiveGap, lossGap]

theorem streaming_identity {r k R : ℕ} (G : M r r) (A : Fin R → M r k) :
    crossNumerator G A = gram G (∑ i, A i) (∑ i, A i) - ∑ i, gram G (A i) (A i) := by
  classical
  unfold crossNumerator gram
  simp_rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_ne,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]

private theorem gram_apply {r k : ℕ} (G : M r r) (A B : M r k) (i j : Fin k) :
    gram G A B i j = ∑ y, ∑ x, G x y * (A x i * B y j) := by
  simp_rw [gram, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem integrable_gram {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {r k : ℕ}
    (G : M r r) (A B : Ω → M r k) (hA : squareIntegrable ν A) (hB : squareIntegrable ν B)
    (i j : Fin k) : Integrable (fun ω => gram G (A ω) (B ω) i j) ν := by
  simp_rw [gram_apply]
  apply integrable_finsetSum
  intro y _
  apply integrable_finsetSum
  intro x _
  exact ((hA x i).integrable_mul (hB y j)).const_mul _

private theorem mean_independent_gram {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {r k : ℕ}
    (G : M r r) (A B : Ω → M r k) (hA : squareIntegrable ν A) (hB : squareIntegrable ν B)
    (indep : IndepFun A B ν) :
    meanMatrix ν (fun ω => gram G (A ω) (B ω)) = gram G (meanMatrix ν A) (meanMatrix ν B) := by
  ext i j
  rw [gram_apply]
  let f (y x : Fin r) (ω : Ω) := G x y * (A ω x i * B ω y j)
  have hf (y x : Fin r) : Integrable (f y x) ν :=
    ((hA x i).integrable_mul (hB y j)).const_mul _
  change (∫ ω, gram G (A ω) (B ω) i j ∂ν) = _
  simp_rw [gram_apply]
  change (∫ ω, ∑ y, ∑ x, f y x ω ∂ν) = _
  rw [integral_finsetSum (f := fun y ω => ∑ x, f y x ω) Finset.univ
    (fun y _ => integrable_finsetSum _ (fun x _ => hf y x))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_finsetSum (f := f y) Finset.univ (fun x _ => hf y x)]
  apply Finset.sum_congr rfl
  intro x _
  unfold f
  rw [integral_const_mul]
  have hEval (a : Fin r) (b : Fin k) : Measurable (fun F : M r k => F a b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  exact congrArg (G x y * ·)
    ((indep.comp (hEval x i) (hEval y j)).integral_mul_eq_mul_integral
      (hA x i).aestronglyMeasurable (hB y j).aestronglyMeasurable)

theorem corrected_expectation {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r k R : ℕ}
    (hR : 2 ≤ R) (G : M r r) (μ : M r k) (A : Fin R → Ω → M r k)
    (_hG : pd G) (hA : ∀ j, squareIntegrable ν (A j))
    (common : ∀ j, meanMatrix ν (A j) = μ)
    (independent : ∀ i j, i ≠ j → IndepFun (A i) (A j) ν) :
    meanMatrix ν (fun ω => corrected G (fun j => A j ω)) = gram G μ μ := by
  classical
  ext u v
  let term (i j : Fin R) (ω : Ω) : ℝ := if i ≠ j then gram G (A i ω) (A j ω) u v else 0
  have hterm (i j : Fin R) : Integrable (term i j) ν := by
    unfold term
    split
    · exact integrable_gram ν G (A i) (A j) (hA i) (hA j) u v
    · exact integrable_zero _ _ _
  have hmean (i j : Fin R) : (∫ ω, term i j ω ∂ν) =
      if i ≠ j then gram G μ μ u v else 0 := by
    unfold term
    by_cases h : i ≠ j
    · have simplify : (fun ω => if i ≠ j then gram G (A i ω) (A j ω) u v else 0) =
          (fun ω => gram G (A i ω) (A j ω) u v) := funext (fun _ => ite_eq_left h)
      rw [simplify, ite_eq_left h]
      have eq := mean_independent_gram ν G (A i) (A j) (hA i) (hA j) (independent i j h)
      rw [common, common] at eq
      exact congrFun (congrFun eq u) v
    · simp [h]
  let w := ((R : ℝ) * ((R : ℝ) - 1))⁻¹
  have transform : meanMatrix ν (fun ω => corrected G (fun j => A j ω)) u v =
      ∫ ω, w * (∑ i, ∑ j, term i j ω) ∂ν := by
    unfold meanMatrix
    congr 1
    funext ω
    unfold corrected crossNumerator
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, w]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    split <;> simp
  rw [transform, integral_const_mul,
    integral_finsetSum (f := fun i ω => ∑ j, term i j ω) _ (fun i _ =>
      integrable_finsetSum (f := term i) _ (fun j _ => hterm i j))]
  have averaged (i : Fin R) : (∫ ω, ∑ j, term i j ω ∂ν) =
      ((R : ℝ) - 1) * gram G μ μ u v := by
    rw [integral_finsetSum (f := term i) _ (fun j _ => hterm i j)]
    simp_rw [hmean]
    have size : ((Finset.univ.erase i).card : ℝ) = (R : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ R)]
      norm_num
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_ne,
      Finset.sum_const, nsmul_eq_mul, size]
  simp_rw [averaged]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hRp : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hnonzero : (R : ℝ) * ((R : ℝ) - 1) ≠ 0 := by positivity
  dsimp [w]
  field_simp

private theorem mean_constant_left {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r k : ℕ} (G : M r r) (μ : M r k) (E : Ω → M r k)
    (hE : squareIntegrable ν E) :
    meanMatrix ν (fun ω => gram G μ (E ω)) = gram G μ (meanMatrix ν E) := by
  ext i j
  rw [gram_apply]
  change (∫ ω, gram G μ (E ω) i j ∂ν) = _
  simp_rw [gram_apply, ← mul_assoc]
  let f (y x : Fin r) (ω : Ω) := (G x y * μ x i) * E ω y j
  have hf (y x : Fin r) : Integrable (f y x) ν :=
    ((hE y j).integrable (by norm_num)).const_mul _
  change (∫ ω, ∑ y, ∑ x, f y x ω ∂ν) = _
  rw [integral_finsetSum (f := fun y ω => ∑ x, f y x ω) Finset.univ
    (fun y _ => integrable_finsetSum _ (fun x _ => hf y x))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_finsetSum (f := f y) Finset.univ (fun x _ => hf y x)]
  apply Finset.sum_congr rfl
  intro x _
  exact integral_const_mul _ _

private theorem gram_transpose {r k : ℕ} (G : M r r) (X Y : M r k) :
    (gram G X Y).transpose = gram G.transpose Y X := by
  simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem mean_constant_right {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r k : ℕ} (G : M r r) (μ : M r k) (E : Ω → M r k)
    (hE : squareIntegrable ν E) :
    meanMatrix ν (fun ω => gram G (E ω) μ) = gram G (meanMatrix ν E) μ := by
  rw [← Matrix.transpose_inj]
  calc
    _ = meanMatrix ν (fun ω => gram G.transpose μ (E ω)) := by
      ext i j
      change (∫ ω, (gram G (E ω) μ).transpose i j ∂ν) =
        ∫ ω, gram G.transpose μ (E ω) i j ∂ν
      simp_rw [gram_transpose]
    _ = _ := (mean_constant_left ν G.transpose μ E hE).trans (gram_transpose _ _ _).symm

theorem population_gram {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r k : ℕ}
    (μ : M r k) (E : Ω → M r k) (G : M r r)
    (_hG : pd G) (hE : squareIntegrable ν E) (centered : meanMatrix ν E = 0) :
    meanMatrix ν (fun ω => gram G (μ + E ω) (μ + E ω)) =
      gram G μ μ + meanMatrix ν (fun ω => gram G (E ω) (E ω)) := by
  have hconst : squareIntegrable ν (fun _ => μ) := fun i j => memLp_const (μ i j)
  have hleft := mean_constant_left ν G μ E hE
  have hright := mean_constant_right ν G μ E hE
  rw [centered] at hleft hright
  have mixedL (i j : Fin k) : (∫ ω, gram G μ (E ω) i j ∂ν) = 0 := by
    simpa [meanMatrix, gram] using congrFun (congrFun hleft i) j
  have mixedR (i j : Fin k) : (∫ ω, gram G (E ω) μ i j ∂ν) = 0 := by
    simpa [meanMatrix, gram] using congrFun (congrFun hright i) j
  ext i j
  let g := gram G μ μ i j
  let f₁ (ω : Ω) := gram G μ (E ω) i j
  let f₂ (ω : Ω) := gram G (E ω) μ i j
  let f₃ (ω : Ω) := gram G (E ω) (E ω) i j
  have h₁ : Integrable f₁ ν := integrable_gram ν G (fun _ => μ) E hconst hE i j
  have h₂ : Integrable f₂ ν := integrable_gram ν G E (fun _ => μ) hE hconst i j
  have h₃ : Integrable f₃ ν := integrable_gram ν G E E hE hE i j
  have expand (ω : Ω) : gram G (μ + E ω) (μ + E ω) i j = g + (f₁ ω + (f₂ ω + f₃ ω)) := by
    simp [g, f₁, f₂, f₃, gram, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
    ring
  simp only [meanMatrix, Matrix.add_apply, expand, g]
  change (∫ ω, g + (f₁ ω + (f₂ ω + f₃ ω)) ∂ν) = g + ∫ ω, f₃ ω ∂ν
  rw [integral_add (f := fun _ => g) (g := fun ω => f₁ ω + (f₂ ω + f₃ ω))
    (integrable_const g) (h₁.add (h₂.add h₃))]
  rw [integral_add (f := f₁) (g := fun ω => f₂ ω + f₃ ω) h₁ (h₂.add h₃),
    integral_add h₂ h₃]
  simp [g, f₁, f₂, mixedL, mixedR]

private theorem quad_expansion {k : ℕ} (H : M k k) (symmetric : H.transpose = H)
    (x h : V k) :
    quad H (x + h) = quad H x + 2 * product h (H.mulVec x) + quad H h := by
  have mixed : product x (H.mulVec h) = product h (H.mulVec x) := by
    change x ⬝ᵥ H.mulVec h = h ⬝ᵥ H.mulVec x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmetric, dotProduct_comm]
  unfold quad
  rw [Matrix.mulVec_add]
  have both : product (x + h) (H.mulVec x + H.mulVec h) =
      product x (H.mulVec x) + product x (H.mulVec h) +
        (product h (H.mulVec x) + product h (H.mulVec h)) := by
    simp [product, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [both, mixed]
  ring

theorem tangent_normal_minimizer {k : ℕ} (H : M k k) (x : V k)
    (symmetric : H.transpose = H) (norm : normalized x)
    (strict : ∀ h : V k, tangent h → h ≠ 0 → 0 < quad H h)
    (normal : ∃ c : ℝ, H.mulVec x = c • one) :
    minOnNormalized H x ∧ ∀ y, minOnNormalized H y → y = x := by
  obtain ⟨c, normal⟩ := normal
  have compare (y : V k) (gn : normalized y) (ne : y ≠ x) : quad H x < quad H y := by
    let h : V k := y - x
    have ht : tangent h := by
      simpa [tangent, h, Pi.sub_apply, Finset.sum_sub_distrib, norm, gn, normalized] using
        congrArg₂ (· - ·) gn norm
    have hn : h ≠ 0 := sub_ne_zero.mpr ne
    have lin : product h (H.mulVec x) = 0 := by
      rw [normal]
      have sum_zero : (∑ i, h i) = 0 := ht
      simp [product, Pi.smul_apply, one, mul_comm (a := c), ← Finset.sum_mul, sum_zero]
    have decompose : y = x + h := by simp [h]
    calc
      quad H x < quad H x + quad H h := lt_add_of_pos_right _ (strict h ht hn)
      _ = quad H y := by rw [← zero_add (quad H h), ← mul_zero (2 : ℝ), ← lin, ← add_assoc,
        ← quad_expansion H symmetric x h, ← decompose]
  refine ⟨⟨norm, ?_⟩, ?_⟩
  · intro y hy
    by_cases eq : y = x
    · simp [eq]
    · exact (compare y hy eq).le
  · intro y hy
    by_contra ne
    exact (compare y hy.1 ne).not_ge (hy.2 x norm)

private theorem interior_stationary {k : ℕ} (H : M k k) (x : V k)
    (symmetric : H.transpose = H) (minimum : minOnPositiveNormalized H x)
    (h : V k) (tang : tangent h) : product h (H.mulVec x) = 0 := by
  have sumX : ∑ i, x i = (k : ℝ) := minimum.1
  have sumH : ∑ i, h i = 0 := tang
  have norm (t : ℝ) : normalized (x + t • h) := by
    simp [normalized, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, sumX, sumH]
  have pos : ∀ᶠ (t : ℝ) in nhds 0, ∀ i, 0 < (x + t • h) i := by
    rw [Filter.eventually_all]
    intro i
    have cont : Continuous fun t : ℝ => x i + t * h i := by fun_prop
    have atZero : (fun _ : ℝ => (0 : ℝ)) 0 < (fun t : ℝ => x i + t * h i) 0 := by
      simpa using minimum.2.1 i
    exact continuousAt_const.eventually_lt cont.continuousAt atZero
  have loc : IsLocalMin (fun t : ℝ => quad H (x + t • h)) 0 := by
    filter_upwards [pos] with t ht
    simpa using minimum.2.2 (x + t • h) (norm t) ht
  have expand (t : ℝ) : quad H (x + t • h) =
      quad H x + ((2 * product h (H.mulVec x)) * t + quad H h * t ^ 2) := by
    have linear : product (t • h) (H.mulVec x) = t * product h (H.mulVec x) := by
      simp [product, Pi.smul_apply, mul_assoc, Finset.mul_sum]
    have quadratic : quad H (t • h) = t ^ 2 * quad H h := by
      simp only [quad, product, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [quad_expansion H symmetric, linear, quadratic]
    ring
  have der₁ : HasDerivAt (fun t : ℝ => (2 * product h (H.mulVec x)) * t)
      (2 * product h (H.mulVec x)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * product h (H.mulVec x))
  have der₂ : HasDerivAt (fun t : ℝ => quad H h * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (quad H h)
  have der : HasDerivAt (fun t : ℝ => quad H (x + t • h)) (2 * product h (H.mulVec x)) 0 := by
    rw [show (fun t : ℝ => quad H (x + t • h)) = _ from funext expand]
    simpa only [Pi.add_apply, add_zero] using (der₁.add der₂).const_add (quad H x)
  linarith only [loc.hasDerivAt_eq_zero der]

private theorem orthogonal_to_tangent {k : ℕ} (u : V k)
    (h : ∀ v : V k, tangent v → product v u = 0) :
    ∃ c : ℝ, u = c • one := by
  by_cases empty : k = 0
  · subst k
    exact ⟨0, funext fun i => i.elim0⟩
  · let a : Fin k := ⟨0, by omega⟩
    refine ⟨u a, funext fun i => ?_⟩
    let v : V k := Pi.single i (1 : ℝ) - Pi.single a (1 : ℝ)
    have ht : tangent v := by
      simp [v, tangent, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
    have eq := h v ht
    have form : product v u = u i - u a := by
      simp [v, product, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]
    rw [form, sub_eq_zero] at eq
    simpa [one] using eq

private theorem quad_gram {r k : ℕ} (G : M r r) (L : M r k) (x : V k) :
    quad (gram G L L) x = quad G (L.mulVec x) := by
  change x ⬝ᵥ (L.transpose * G * L).mulVec x = L.mulVec x ⬝ᵥ G.mulVec (L.mulVec x)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

theorem population_bias_criterion {r k : ℕ} (G : M r r) (μ : M r k)
    (K : M k k) (a : V k)
    (hG : pd G) (hK : psd K) (hscale : exactScale μ a) (hident : identifiable μ) :
    minOnPositiveNormalized (gram G μ μ + K) a ↔
      ∃ c : ℝ, K.mulVec a = c • one := by
  let H := gram G μ μ + K
  have symmetric : H.transpose = H := by
    simp only [H, Matrix.transpose_add, gram_transpose, hG.1, hK.1]
  have mulVec : H.mulVec a = K.mulVec a := by
    simp [H, Matrix.add_mulVec, gram, ← Matrix.mulVec_mulVec, hscale.2.2]
  change minOnPositiveNormalized H a ↔ _
  constructor
  · intro minimum
    apply orthogonal_to_tangent
    intro v hv
    exact mulVec ▸ interior_stationary H a symmetric minimum v hv
  · intro normal
    have strict (h : V k) (ht : tangent h) (hn : h ≠ 0) : 0 < quad H h := by
      have nz : μ.mulVec h ≠ 0 := fun hz => hn (hident h ht hz)
      have expand : quad H h = quad (gram G μ μ) h + quad K h := by
        simp [H, quad, product, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [expand, quad_gram]
      exact add_pos_of_pos_of_nonneg (hG.2 _ nz) (hK.2 h)
    have hnorm : normalized a := hscale.1
    have min := (tangent_normal_minimizer H a symmetric hnorm strict (mulVec ▸ normal)).1
    exact ⟨hnorm, hscale.2.1, fun y hy _ => min.2 y hy⟩

end
end SDMWeights
