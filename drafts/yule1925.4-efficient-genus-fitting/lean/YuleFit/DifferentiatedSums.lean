module
public import YuleFit.ScoreInner
public import YuleFit.UniformEnvelopes
public import YuleFit.Derivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Topology

lemma weighted_prob_summable (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (g : ℕ → ℝ) (hg : LinearGrowth g) : Summable (fun k => g k*prob a θ k) := by
  simpa only [mul_one,one_mul,mul_comm] using
    model_product_summable a θ ha hb hθ hg (growth_const 1)

/-- Differentiation of the actual genus-size series, justified on an open cutoff interval. -/
lemma weighted_cutoff_derivative (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (g : ℕ → ℝ) (hg : LinearGrowth g) :
    HasDerivAt (fun x => ∑' k,g k*prob x θ k) (∑' k,g k*partialA a θ k) a := by
  obtain ⟨C,hC,bC⟩ := cutoff_uniform_envelope a θ ha hb
  obtain ⟨D,hD,bD⟩ := hg
  have hu : Summable (fun k : ℕ => (D*C)*((k+1:ℝ)^2*(1-a/2)^k)) :=
    (geometric_polynomial_summable (a/2) (by linarith) (by linarith)).mul_left (D*C)
  apply hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (F := ℝ) (g := fun k x => g k*prob x θ k) (g' := fun k x => g k*partialA x θ k)
    (y₀ := a) (y := a) (t := Set.Ioo (a/2) ((a+1)/2))
  · intro k x hx
    exact ((score_gradient_core x θ (by linarith [hx.1]) (by linarith [hx.2]) hθ k).1).const_mul (g k)
  · intro k x hx
    rw [norm_mul]
    calc _ ≤ (D*(k+1:ℝ))*(C*(k+1:ℝ)*(1-a/2)^k) :=
           mul_le_mul (bD k) (bC x ⟨hx.1.le,hx.2.le⟩ k) (norm_nonneg _) (by positivity)
         _ = (D*C)*((k+1:ℝ)^2*(1-a/2)^k) := by ring
  · exact ⟨by linarith,by linarith⟩
  · exact weighted_prob_summable a θ ha hb hθ g ⟨D,hD,bD⟩
  · exact ⟨by linarith,by linarith⟩

/-- The shape derivative series is dominated before any interchange is made. -/
lemma weighted_shape_derivative (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (g : ℕ → ℝ) (hg : LinearGrowth g) :
    HasDerivAt (fun x => ∑' k,g k*prob a x k) (∑' k,g k*partialShape a θ k) θ := by
  obtain ⟨C,hC,bC⟩ := shape_uniform_envelope a θ ha hb hθ
  obtain ⟨D,hD,bD⟩ := hg
  have hu : Summable (fun k : ℕ => (D*C)*((k+1:ℝ)^2*(1-a)^k)) :=
    (geometric_polynomial_summable a ha hb).mul_left (D*C)
  apply hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (F := ℝ) (g := fun k x => g k*prob a x k) (g' := fun k x => g k*partialShape a x k)
    (y₀ := θ) (y := θ) (t := Set.Ioo (θ/2) (θ+1))
  · intro k x hx
    exact ((score_gradient_core a x ha hb (by linarith [hx.1]) k).2).const_mul (g k)
  · intro k x hx
    rw [norm_mul]
    calc _ ≤ (D*(k+1:ℝ))*(C*(1-a)^k) :=
           mul_le_mul (bD k) (bC x ⟨hx.1.le,hx.2.le⟩ k) (norm_nonneg _) (by positivity)
         _ ≤ (D*C)*((k+1:ℝ)^2*(1-a)^k) := by
           have kp : 1≤(k+1:ℝ) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
           nlinarith [mul_nonneg (mul_nonneg hD hC) (pow_nonneg (sub_pos.mpr hb).le k),
             mul_nonneg (mul_nonneg (mul_nonneg hD hC) (pow_nonneg (sub_pos.mpr hb).le k))
               (mul_nonneg (by positivity : 0≤(k+1:ℝ)) (sub_nonneg.mpr kp))]
  · exact ⟨by linarith,by linarith⟩
  · exact weighted_prob_summable a θ ha hb hθ g ⟨D,hD,bD⟩
  · exact ⟨by linarith,by linarith⟩

end YuleFit
