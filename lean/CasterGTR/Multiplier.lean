module

public import CasterGTR.CalibrateMatrix
public import Wastral.Basic.Probability.ExponentialIntegrals

/-!
# A hidden rate multiplier can reverse the fitted comparison

The cherries ab and cd have age one. Their parent is δ units older. The
terminal rates are L,H,L,H and all ancestral rates are u. A single random
multiplier applies to every population at a locus.
-/

@[expose] public noncomputable section

open Real MeasureTheory ProbabilityTheory Filter Finset Topology

namespace CasterGTR.Multiplier

variable {k u g g₀ g₁ L H : ℝ}

/-- For terminal rates s and t the extra duration d is zero within a
cherry and δ between cherries. -/
def component (k u g s t d : ℝ) : ℝ :=
  exp (-k*g*(s+t+2*u*d)) / (1+2*k*g*u)

def pooled (k u g₀ g₁ s t d : ℝ) : ℝ :=
  (component k u g₀ s t d + component k u g₁ s t d) / 2

theorem pooled_symm (k u g₀ g₁ s t d : ℝ) :
    pooled k u g₀ g₁ s t d = pooled k u g₀ g₁ t s d := by
  simp only [pooled, component, add_comm s t]

/-- The exponential waiting time after divergence. Paper `lem:reverse`. -/
theorem component_integral (hk : 0 ≤ k) (hu : 0 < u) (hg : 0 < g) (s t d : ℝ) :
    (∫ w, exp (-k*g*(s+t+2*u*(d+w))) ∂expMeasure 1) = component k u g s t d := by
  have he (w : ℝ) : exp (-k*g*(s+t+2*u*(d+w))) =
      exp (-k*g*(s+t+2*u*d)) * exp (-(2*k*g*u*w)) := by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_exp_neg_mul_expMeasure one_pos (by positivity), component]
  ring

/-- Average the waiting time to the first common ancestor and the
equiprobable choices of the multiplier. -/
theorem pooled_integral (hk : 0 ≤ k) (hu : 0 < u) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (s t d : ℝ) :
    ((∫ w, exp (-k*g₀*(s+t+2*u*(d+w))) ∂expMeasure 1) +
     (∫ w, exp (-k*g₁*(s+t+2*u*(d+w))) ∂expMeasure 1)) / 2 = pooled k u g₀ g₁ s t d := by
  rw [component_integral hk hu hg₀, component_integral hk hu hg₁, pooled]

theorem pooled_pos (hk : 0 ≤ k) (hu : 0 < u) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (s t d : ℝ) : 0 < pooled k u g₀ g₁ s t d := by
  unfold pooled component
  positivity

private theorem separated {a b c d z w : ℝ} (hz : 0 < z) (hw : 0 < w) (h : a*d < b*c) :
    ((a*b*z + c*d*w)/2)^2 < ((a*a*z + c*c*w)/2)*((b*b*z + d*d*w)/2) := by
  have hs := mul_pos (mul_pos hz hw) (sq_pos_of_pos (sub_pos.mpr h))
  linarith only [hs]

/-- At zero internal duration the determinant is a positive multiple
of the square of the difference of the two cross products. Paper `lem:reverse`. -/
theorem strict_at_zero (hk : 0 < k) (hLH : L < H) (hu : 0 < u)
    (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    (pooled k u g₀ g₁ L H 0)^2 <
      pooled k u g₀ g₁ L L 0 * pooled k u g₀ g₁ H H 0 := by
  have h₁ := hg₀.trans hg
  have hsep : exp (-k*g₀*L) * exp (-k*g₁*H) < exp (-k*g₀*H) * exp (-k*g₁*L) := by
    rw [← exp_add, ← exp_add, exp_lt_exp]
    linarith only [mul_pos (mul_pos hk (sub_pos.mpr hg)) (sub_pos.mpr hLH)]
  have he (v s t : ℝ) : component k u v s t 0 =
      exp (-k*v*s) * exp (-k*v*t) * (1+2*k*v*u)⁻¹ := by
    rw [component, div_eq_mul_inv, ← exp_add]
    ring_nf
  simp only [pooled, he]
  exact separated (by positivity) (by positivity) hsep

/-- For a reference r in the quartet, the surviving pair xy of xy|zr
has the split product as numerator. The denominator is the product of
all correlations incident to r, independent of the candidate split. -/
theorem product_ratio (xy xr yr zr : ℝ) (hz : 0 < zr) :
    xy / (xr * yr) = (xy * zr) / (xr * yr * zr) := by
  rw [mul_div_mul_right _ _ hz.ne']

private theorem shortening (hk : 0 < k) (hu : 0 < u) (hg : 0 < g)
    (s t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    component k u g s t δ < component k u g s t 0 := by
  unfold component
  refine div_lt_div_of_pos_right (exp_lt_exp.mpr ?_) (by positivity)
  linarith only [mul_pos (mul_pos (mul_pos hk hg) hu) hδ]

/-- For a positive mode the product on ad|bc lies below that on ab|cd,
which lies below that on ac|bd. Paper `lem:reverse`. -/
theorem product_order (hk : 0 < k) (hLH : L < H) (hu : 0 < u)
    (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (pooled k u g₀ g₁ L H δ)^2 < (pooled k u g₀ g₁ L H 0)^2 ∧
      (pooled k u g₀ g₁ L H 0)^2 <
        pooled k u g₀ g₁ L L δ * pooled k u g₀ g₁ H H δ := by
  have hc : Continuous (fun d => pooled k u g₀ g₁ L L d * pooled k u g₀ g₁ H H d) := by
    unfold pooled component
    fun_prop
  have hp := pooled_pos hk.le hu hg₀ (hg₀.trans hg)
  have he := (hc.continuousAt (x := 0)).eventually (lt_mem_nhds (strict_at_zero hk hLH hu hg₀ hg))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hδ hpos
  refine ⟨(sq_lt_sq₀ (hp _ _ _).le (hp _ _ _).le).mpr ?_, hδ⟩
  exact div_lt_div_of_pos_right (add_lt_add (shortening hk hu hg₀ L H hpos)
    (shortening hk hu (hg₀.trans hg) L H hpos)) (by norm_num)

/-- The incorrect split ac|bd wins for every choice of reference.
D gives the positive product of the incident correlations in each mode. Paper `lem:reverse`. -/
theorem wrong_winner {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hne : ∃ i, 0 < f i)
    (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ D : α → ℝ, (∀ i, 0 < D i) →
      (∑ i, (pooled (f i) u g₀ g₁ L H δ)^2 / D i) <
        (∑ i, (pooled (f i) u g₀ g₁ L H 0)^2 / D i) ∧
      (∑ i, (pooled (f i) u g₀ g₁ L H 0)^2 / D i) <
        ∑ i, pooled (f i) u g₀ g₁ L L δ * pooled (f i) u g₀ g₁ H H δ / D i := by
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, 0 < f i →
      (pooled (f i) u g₀ g₁ L H δ)^2 < (pooled (f i) u g₀ g₁ L H 0)^2 ∧
      (pooled (f i) u g₀ g₁ L H 0)^2 <
        pooled (f i) u g₀ g₁ L L δ * pooled (f i) u g₀ g₁ H H δ := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : 0 < f i
    · exact (product_order hi hLH.2 hu hg₀ hg).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ hp => (hi hp).elim
  obtain ⟨j, hj⟩ := hne
  filter_upwards [hall] with δ hδ
  intro D hD
  constructor
  · refine sum_lt_sum (fun i _ => ?_)
      ⟨j, mem_univ j, div_lt_div_of_pos_right (hδ j hj).1 (hD j)⟩
    rcases (hf i).eq_or_lt with hi | hi
    · simp [← hi, pooled, component]
    · exact (div_lt_div_of_pos_right (hδ i hi).1 (hD i)).le
  · refine sum_lt_sum (fun i _ => ?_)
      ⟨j, mem_univ j, div_lt_div_of_pos_right (hδ j hj).2 (hD j)⟩
    rcases (hf i).eq_or_lt with hi | hi
    · simp [← hi, pooled, component]
    · exact (div_lt_div_of_pos_right (hδ i hi).2 (hD i)).le

/-- Contribution of one mode to the fitted within-cherry score ab. -/
def ab (k u g₀ g₁ L H δ : ℝ) : ℝ :=
  pooled k u g₀ g₁ L H 0 / (pooled k u g₀ g₁ L H δ * pooled k u g₀ g₁ H H δ)

/-- Contribution of the same mode to the crossed score ac. -/
def ac (k u g₀ g₁ L H δ : ℝ) : ℝ :=
  pooled k u g₀ g₁ L L δ / (pooled k u g₀ g₁ L H δ * pooled k u g₀ g₁ L H 0)

/-- With reference d, the comparison uses only the pairs ab and ac. -/
theorem wrong_comparison {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hne : ∃ i, 0 < f i)
    (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), (∑ i, ab (f i) u g₀ g₁ L H δ) < ∑ i, ac (f i) u g₀ g₁ L H δ := by
  filter_upwards [wrong_winner hf hne hLH hu hg₀ hg] with δ hδ
  let D := fun i => pooled (f i) u g₀ g₁ L H δ * pooled (f i) u g₀ g₁ H H δ *
    pooled (f i) u g₀ g₁ L H 0
  have hp (i) := pooled_pos (hf i) hu hg₀ (hg₀.trans hg)
  have hD (i) : 0 < D i := mul_pos (mul_pos (hp i _ _ _) (hp i _ _ _)) (hp i _ _ _)
  have ha (i) : ab (f i) u g₀ g₁ L H δ = (pooled (f i) u g₀ g₁ L H 0)^2 / D i := by
    rw [ab, sq]
    exact product_ratio _ _ _ _ (hp i _ _ _)
  have hb (i) : ac (f i) u g₀ g₁ L H δ =
      pooled (f i) u g₀ g₁ L L δ * pooled (f i) u g₀ g₁ H H δ / D i := by
    rw [ac, product_ratio _ _ _ _ (hp i H H δ)]
    unfold D
    ring_nf
  simp_rw [ha, hb]
  exact (hδ D hD).2

end CasterGTR.Multiplier
