module
public import PivotPaths.Defs
public noncomputable section
namespace PivotPaths
open scoped BigOperators

theorem row_normalize {I : Type*} [Fintype I] (a x : I → ℝ) (aq s : ℝ) (hs : s ≠ 0) :
    row a x + aq*s=1 ↔ row a (fun i => x i/s) - 1/s = -aq := by
  have h : row a (fun i => x i/s) = row a x/s := by
    unfold row;rw [Finset.sum_div];simp [mul_div_assoc]
  rw [h]
  constructor <;> intro h' <;> field_simp [hs] at * <;> linarith

theorem coordinate_inverse (s x : ℝ) (hs : s ≠ 0) :
    (1/(1/s)=s) ∧ (x/s)/(1/s)=x := by constructor <;> field_simp

theorem linear_objective (N D s d τ : ℝ) (hs : s≠0) (h : s+d*τ≠0) :
    (N+D*τ)/(s+d*τ) = N/s+reduced N D s d*step s d τ := by
  unfold reduced step
  rw [← mul_div_assoc, div_eq_iff h, add_mul, div_mul_cancel₀ _ h]
  field_simp
  ring

theorem derivative_scale (N D s d : ℝ) (hs : s≠0) :
    reduced N D s d = s*rate N D s d := by
  unfold reduced rate
  field_simp

theorem actual_derivative (N D s d : ℝ) (hs : s≠0) :
    HasDerivAt (fun τ : ℝ => (N+D*τ)/(s+d*τ)) (rate N D s d) 0 := by
  have hD := (hasDerivAt_const (0:ℝ) N).add ((hasDerivAt_id (0:ℝ)).const_mul D)
  have hd := (hasDerivAt_const (0:ℝ) s).add ((hasDerivAt_id (0:ℝ)).const_mul d)
  have h := hD.div hd (by simpa using hs)
  change HasDerivAt (fun τ : ℝ => (N+D*τ)/(s+d*τ))
    (((0 + D * 1) * (s + d * 0) - (N + D * 0) * (0 + d * 1)) / (s + d * 0)^2) 0 at h
  simpa [rate, mul_comm D s] using h

theorem ordered_step (s d t u : ℝ) (hs : 0<s) (ht : 0<s+d*t) (hu : 0<s+d*u) :
    step s d t < step s d u ↔ t<u := by
  unfold step;rw [div_lt_div_iff₀ ht hu];constructor
  · intro h
    by_contra! hrev
    nlinarith [mul_le_mul_of_nonneg_left hrev hs.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hs]

theorem positive_endpoint (s d N D T : ℝ) (hs : 0<s) (ht : 0<T) (hfeas : 0 ≤ s + d*T)
    (budget : s+d*T=0 → 0 ≤ N + D*T) (improve : s*D-N*d<0) :
    0<s+d*T := by
  by_contra! h
  have hz : s+d*T=0 := le_antisymm h hfeas
  have hN := budget hz
  have hneg := mul_neg_of_neg_of_pos improve ht
  have heq : (s*D-N*d)*T = s*(N+D*T) := by linear_combination -N*hz
  rw [heq] at hneg
  linarith [mul_nonneg hs.le hN]

theorem moved_coordinate (s d T v δ : ℝ) (hs : s≠0) (h : s+d*T≠0) :
    (v+δ*T)/(s+d*T) = v/s+(δ-v*d/s)*step s d T := by
  exact linear_objective v δ s d T hs h

theorem blockers_match (s d T v δ : ℝ) (hs : 0<s) (hT : 0≤T) (hv : 0≤v)
    (h : 0<s+d*T) :
    blocking v δ T ↔ blocking (v/s) (δ-v*d/s) (step s d T) := by
  have id := moved_coordinate s d T v δ hs.ne' h.ne'
  have z : (v+δ*T)/(s+d*T)=0 ↔ v+δ*T=0 := div_eq_zero_iff.trans (by simp [h.ne'])
  have hzero :  v/s+(δ-v*d/s)*step s d T=0 ↔ v+δ*T=0 := by rw [← id];exact z
  unfold blocking
  by_cases ht : T=0
  · subst T
    by_cases hz : v = 0
    · simp [step, hz]
    · simp [step, hz, hs.ne']
  · have ht' : 0<T := lt_of_le_of_ne hT (Ne.symm ht)
    have ha : 0<step s d T := div_pos ht' h
    constructor
    · rintro ⟨hd,hb⟩;have hc := hzero.mpr hb
      have vp : 0<v/s := div_pos (by nlinarith [mul_neg_of_neg_of_pos hd ht']) hs
      refine ⟨?_,hc⟩
      by_contra! neg
      nlinarith [mul_nonneg neg ha.le]
    · rintro ⟨hd,hc⟩;have hb := hzero.mp hc
      have vp : 0<v/s := by nlinarith [mul_neg_of_neg_of_pos hd ha]
      have vpos : 0<v := (div_pos_iff_of_pos_right hs).mp vp
      refine ⟨?_,hb⟩
      by_contra! neg; nlinarith [mul_nonneg neg hT]

theorem choices_match {I : Type*} (r lp : I → ℝ) (s : ℝ) (hs : 0<s)
    (factor : ∀ i,lp i=s*r i) (i j : I) : (lp i<0 ↔ r i<0) ∧ (lp i≤lp j ↔ r i≤r j) := by
  rw [factor i, factor j]
  refine ⟨?_, mul_le_mul_iff_right₀ hs⟩
  simpa using (mul_lt_mul_iff_right₀ hs : s * r i < s * 0 ↔ r i < 0)

theorem expected_steps {I : Type*} [Fintype I] (prob a b : I → ℝ) (pathwise : ∀ i,a i=b i) :
    (∑ i,prob i*a i)=∑ i,prob i*b i := by simp [pathwise]

end PivotPaths
