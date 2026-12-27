import AlternativePenalties.Entropy
import AlternativePenalties.Profiles
import AlternativePenalties.Moments

open scoped BigOperators

namespace AlternativePenalties

private theorem siteMix_sub {K : ℕ} (v w l : Vec K) :
    siteMix v l - siteMix w l = ∑ k, (v k - w k) * l k := by
  simp [siteMix, inner, sub_mul, Finset.sum_sub_distrib]

private theorem site_tangent (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ (a - b) / b := by
  have bound := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at bound
  simpa only [sub_div, div_self hb.ne'] using bound

/-- The finite marginal log likelihood is bounded by its tangent on the simplex. -/
theorem mixture_tangent {n K : ℕ} (f : Vec n) (p : Fin n → Vec K) (v w : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hv : simplex v) (hw : simplex w) :
    mixtureLL f p v - mixtureLL f p w ≤ inner (llGradient f p w) (v - w) := by
  have bound (i : Fin n) := mul_le_mul_of_nonneg_left
    (site_tangent (siteMix v (p i)) (siteMix w (p i))
      (siteMix_positive v (p i) hv (hp i)) (siteMix_positive w (p i) hw (hp i))) (hf.1 i)
  unfold mixtureLL
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, f i * ((siteMix v (p i) - siteMix w (p i)) / siteMix w (p i)) :=
      Finset.sum_le_sum fun i _ => bound i
    _ = inner (llGradient f p w) (v - w) := by
      unfold inner llGradient
      simp_rw [siteMix_sub, Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _; ring

private theorem moments_sub {K q : ℕ} (r v w : Vec K) :
    rateMoments (q := q) r (v - w) = rateMoments r v - rateMoments r w := by
  funext j
  simp only [rateMoments, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem normSq_diff_affine {K : ℕ} (u v : Vec K) :
    normSq v - normSq u = 2 * inner u (v - u) + normSq (v - u) := by
  unfold normSq inner
  simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The twice-expanded quadratic supplies a global tangent bound with a negative remainder. -/
theorem penalized_tangent {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π w v : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hw : simplex w) (hv : simplex v)
    (strength : ℝ) :
    penalizedMix (q := q) f p r π strength v - penalizedMix (q := q) f p r π strength w ≤
      inner (penalizedGrad (q := q) f p r π strength w) (v - w) -
        strength * normSq (rateMoments (q := q) r (v - w)) := by
  let base : Vec q := rateMoments r w - rateMoments r π
  let final : Vec q := rateMoments r v - rateMoments r π
  have delta : final - base = rateMoments (q := q) r (v - w) := by
    rw [moments_sub]
    dsimp [final,base]
    abel
  have penalty : normSq final - normSq base =
      2 * inner base (rateMoments (q := q) r (v - w)) + normSq (rateMoments (q := q) r (v - w)) := by
    rw [normSq_diff_affine, delta]
  have linear : inner (penalizedGrad (q := q) f p r π strength w) (v - w) =
      inner (llGradient f p w) (v - w) - 2 * strength * inner base (rateMoments (q := q) r (v - w)) := by
    have matching : (∑ k, (∑ j : Fin q, r k ^ (j.val + 1) * base j) * (v k - w k)) =
          inner base (rateMoments (q := q) r (v - w)) := by
      unfold inner rateMoments
      simp only [Finset.sum_mul, Finset.mul_sum, Pi.sub_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _; ring
    unfold inner penalizedGrad
    simp only [Pi.sub_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ k, llGradient f p w k * (v k - w k)) - 2 * (strength *
      (∑ k, (∑ j : Fin q, r k ^ (j.val + 1) * base j) * (v k - w k))) = _
    rw [matching]
    rfl
  rw [linear]
  change (mixtureLL f p v - strength * normSq final) - (mixtureLL f p w - strength * normSq base) ≤ _
  have gain := mixture_tangent f p v w hf hp hv hw
  have diff := congrArg (fun x => strength * x) penalty
  linarith

/-- The conditional-gradient gap is a global objective certificate on the simplex. -/
theorem conditional_gradient_certificate {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π w v : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hw : simplex w) (hv : simplex v)
    (strength : ℝ) (hstrength : 0 ≤ strength) (M : ℝ)
    (hM : ∀ k, penalizedGrad (q := q) f p r π strength w k ≤ M) :
    penalizedMix (q := q) f p r π strength v - penalizedMix (q := q) f p r π strength w ≤
      M - inner (penalizedGrad (q := q) f p r π strength w) w := by
  let G := penalizedGrad (q := q) f p r π strength w
  have cert : inner G v ≤ M := calc
    _ ≤ ∑ k, M * v k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hM k) (hv.1 k)
    _ = _ := by rw [← Finset.mul_sum, hv.2, mul_one]
  have linear : inner G (v - w) = inner G v - inner G w := by
    simp [inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have majorant := penalized_tangent (q := q) f p r π w v hf hp hw hv strength
  change _ ≤ inner G (v - w) - strength * normSq (rateMoments (q := q) r (v - w)) at majorant
  rw [linear] at majorant
  linarith [mul_nonneg hstrength (normSq_nonneg (rateMoments (q := q) r (v - w)))]


private theorem centered_inner {K : ℕ} (g z : Vec K) (zero : ∑ k, z k = 0) :
    inner (center g) z = inner g z := by
  simp only [inner, center, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, zero, mul_zero, sub_zero]

private theorem fixed_grid_distance_bound {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π w : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hπ : simplex π) (hw : simplex w)
    (strength σ : ℝ) (hstrength : 0 < strength) (hσ : 0 < σ)
    (hcoer : ∀ z : Vec K, (∑ k, z k) = 0 →
      σ^2 * normSq z ≤ normSq (rateMoments (q := q) r z))
    (gain : penalizedMix (q := q) f p r π strength π ≤ penalizedMix (q := q) f p r π strength w) :
    norm2 (w - π) ≤ norm2 (center (llGradient f p π)) / (strength * σ^2) := by
  let z := w - π
  have zero : ∑ k, z k = 0 := by simp [z, Finset.sum_sub_distrib, hw.2, hπ.2]
  let g := center (llGradient f p π)
  have eq := moments_sub (q := q) r w π
  have base : penalizedMix (q := q) f p r π strength π = mixtureLL f p π := by
    simp [penalizedMix,normSq,inner]
  change _ ≤ mixtureLL f p w - strength * normSq (rateMoments (q := q) r w - rateMoments r π) at gain
  rw [base, ← eq] at gain
  have tangent := mixture_tangent f p w π hf hp hw hπ
  rw [← centered_inner _ _ zero] at tangent
  have norms := mul_le_mul_of_nonneg_left (hcoer z zero) hstrength.le
  have cauchy : inner g z ≤ norm2 g * norm2 z := by
    simpa [inner, norm2, normSq, pow_two] using
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ g z)
  have main : strength * σ^2 * normSq z ≤ norm2 g * norm2 z := by
    change mixtureLL f p w - mixtureLL f p π ≤ inner g z at tangent
    change mixtureLL f p π ≤ mixtureLL f p w - strength * normSq (rateMoments (q := q) r z) at gain
    calc
      _ ≤ strength * normSq (rateMoments (q := q) r z) := by simpa only [mul_assoc] using norms
      _ ≤ inner g z := by linarith
      _ ≤ _ := cauchy
  change norm2 z ≤ norm2 g / (strength * σ ^ 2)
  by_cases zn : normSq z = 0
  · unfold norm2 at *
    rw [zn, Real.sqrt_zero]
    exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
  · have positive : 0 < norm2 z := Real.sqrt_pos.mpr (lt_of_le_of_ne (normSq_nonneg z) (Ne.symm zn))
    have sq : norm2 z ^ 2 = normSq z := Real.sq_sqrt (normSq_nonneg z)
    have cancel : (strength * σ^2 * norm2 z) * norm2 z ≤ norm2 g * norm2 z := by
      rw [mul_assoc, ← pow_two, sq]
      exact main
    have final := (mul_le_mul_iff_left₀ positive).mp cancel
    apply (le_div_iff₀ (by positivity : 0 < strength * σ^2)).mpr
    simpa only [mul_comm (norm2 z)] using final

private theorem unique_fixed_grid {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (strength σ : ℝ) (hstrength : 0 < strength) (hσ : 0 < σ)
    (hcoer : ∀ z : Vec K, (∑ k, z k) = 0 →
      σ^2 * normSq z ≤ normSq (rateMoments (q := q) r z))
    {u v : Vec K} (hu : simplex u) (hv : simplex v)
    (bestU : ∀ w, simplex w → penalizedMix (q := q) f p r π strength w ≤ penalizedMix (q := q) f p r π strength u)
    (bestV : ∀ w, simplex w → penalizedMix (q := q) f p r π strength w ≤ penalizedMix (q := q) f p r π strength v) :
    u = v := by
  let mid : Vec K := fun k => (u k + v k) / 2
  have feasible : simplex mid := by
    refine ⟨fun k => by dsimp [mid]; linarith [hu.1 k,hv.1 k], ?_⟩
    simp [mid, ← Finset.sum_div, Finset.sum_add_distrib, hu.2, hv.2]
  have common := penalized_tangent (q := q) f p r π mid u hf hp feasible hu strength
  have other := penalized_tangent (q := q) f p r π mid v hf hp feasible hv strength
  have cost := bestU mid feasible
  have cost' := bestV mid feasible
  let g := penalizedGrad (q := q) f p r π strength mid
  have cancel : inner g (u - mid) + inner g (v - mid) = 0 := by
    unfold inner
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by simp only [Pi.sub_apply, mid]; ring
  by_contra diff
  have nz : u - mid ≠ 0 := by
    intro eq
    apply diff
    funext k
    have atK := congrFun eq k
    change u k - (u k + v k) / 2 = 0 at atK
    linarith
  have zero : ∑ k, (u - mid) k = 0 := by simp [Finset.sum_sub_distrib, hu.2, feasible.2]
  have coercive := hcoer (u - mid) zero
  have posNorm : 0 < normSq (u - mid) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt (normSq_zero_iff _).mp nz))
  have pos : 0 < normSq (rateMoments (q := q) r (u - mid)) :=
    (mul_pos (by positivity : 0 < σ^2) posNorm).trans_le coercive
  have strict := mul_pos hstrength pos
  have right := mul_nonneg hstrength.le (normSq_nonneg (rateMoments (q := q) r (v - mid)))
  dsimp [g] at cancel
  linarith

/-- A positive fixed grid has a unique penalized optimum and a quantitative target limit. -/
theorem marginal_mixture_optimizer {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hπ : simplex π)
    (strength σ : ℝ) (hstrength : 0 < strength) (hσ : 0 < σ)
    (hcoer : ∀ z : Vec K, (∑ k, z k) = 0 →
      σ^2 * normSq z ≤ normSq (rateMoments (q := q) r z)) :
    ∃! w : Vec K, simplex w ∧
      (∀ v, simplex v → penalizedMix (q := q) f p r π strength v ≤ penalizedMix (q := q) f p r π strength w) ∧
      norm2 (w - π) ≤ norm2 (center (llGradient f p π)) / (strength * σ^2) := by
  have compact : IsCompact {w : Vec K | simplex w} := isCompact_stdSimplex ℝ (Fin K)
  have mix (i : Fin n) : Continuous fun w => siteMix w (p i) := by
    unfold siteMix inner
    fun_prop
  have whole : ContinuousOn (mixtureLL f p) {w | simplex w} := by
    unfold mixtureLL
    apply continuousOn_finsetSum _
    intro i _
    exact continuousOn_const.mul ((mix i).continuousOn.log (fun w hw => (siteMix_positive w (p i) hw (hp i)).ne'))
  have penalty : Continuous fun w => normSq (rateMoments (q := q) r w - rateMoments r π) := by
    unfold normSq inner
    simp only [Pi.sub_apply, rateMoments]
    fun_prop
  have objective : ContinuousOn (penalizedMix (q := q) f p r π strength) {w | simplex w} :=
    whole.sub ((continuous_const.mul penalty).continuousOn)
  obtain ⟨w, hw, maximal⟩ := compact.exists_isMaxOn ⟨π,hπ⟩ objective
  refine ⟨w, ⟨hw, maximal, fixed_grid_distance_bound f p r π w hf hp hπ hw strength σ hstrength hσ hcoer
    (maximal hπ)⟩, ?_⟩
  intro cand ⟨hc, best, _⟩
  exact unique_fixed_grid (q := q) f p r π hf hp strength σ hstrength hσ hcoer hc hw best maximal

end AlternativePenalties
