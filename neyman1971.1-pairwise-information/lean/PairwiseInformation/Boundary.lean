import PairwiseInformation.Main

/-! Polynomial sufficiency, allowing zero category probabilities. -/
namespace PairwiseInformation

noncomputable def threeSingletons (p : Weights) : ℝ := p.b * p.c * p.d

noncomputable def equalAndDifferent (p : Weights) : ℝ := p.a * p.e ^ 2

/-- The homogeneous cubic relation, expressed without division or logarithms. -/
def CubicCompatible (p q : Weights) : Prop :=
  threeSingletons p * equalAndDifferent q = threeSingletons q * equalAndDifferent p

def addSingletons (x : Counts) (k : ℕ) : Counts :=
  ⟨x.a, x.b + k, x.c + k, x.d + k, x.e⟩

def addEqualDifferent (x : Counts) (k : ℕ) : Counts :=
  ⟨x.a + k, x.b, x.c, x.d, x.e + 2 * k⟩

theorem likelihood_addSingletons (p : Weights) (x : Counts) (k : ℕ) :
    likelihood p (addSingletons x k) = likelihood p x * (threeSingletons p) ^ k := by
  simp only [likelihood, addSingletons, threeSingletons, pow_add, mul_pow]
  ring

theorem likelihood_addEqualDifferent (p : Weights) (x : Counts) (k : ℕ) :
    likelihood p (addEqualDifferent x k) = likelihood p x * (equalAndDifferent p) ^ k := by
  simp only [likelihood, addEqualDifferent, equalAndDifferent, pow_add, pow_mul, mul_pow]
  ring

theorem ordered_fibre_normal_form (x y : Counts) (h : summary x = summary y)
    (ha : x.a ≤ y.a) : ∃ z k, x = addSingletons z k ∧ y = addEqualDifferent z k := by
  obtain ⟨hb, hc, hd, he⟩ := (same_summary_iff x y).mp h
  refine ⟨⟨x.a, y.b, y.c, y.d, x.e⟩, y.a - x.a, ?_, ?_⟩ <;>
    ext <;> simp only [addSingletons, addEqualDifferent] <;> omega

theorem ordered_cross_of_cubic (p q : Weights) (hC : CubicCompatible p q)
    (x y : Counts) (h : summary x = summary y) (ha : x.a ≤ y.a) :
    likelihood p x * likelihood q y = likelihood q x * likelihood p y := by
  obtain ⟨z, k, rfl, rfl⟩ := ordered_fibre_normal_form x y h ha
  rw [likelihood_addSingletons, likelihood_addEqualDifferent,
    likelihood_addSingletons, likelihood_addEqualDifferent]
  calc
    _ = (likelihood p z * likelihood q z) *
        (threeSingletons p * equalAndDifferent q) ^ k := by rw [mul_pow]; ring
    _ = (likelihood p z * likelihood q z) *
        (threeSingletons q * equalAndDifferent p) ^ k := by rw [hC]
    _ = _ := by rw [mul_pow]; ring

/-- Polynomial factorization proves sufficiency on boundary supports as well. -/
theorem cross_of_cubic (p q : Weights) (hC : CubicCompatible p q)
    (x y : Counts) (h : summary x = summary y) :
    likelihood p x * likelihood q y = likelihood q x * likelihood p y := by
  by_cases ha : x.a ≤ y.a
  · exact ordered_cross_of_cubic p q hC x y h ha
  · have hc := ordered_cross_of_cubic p q hC y x h.symm (by omega)
    nlinarith only [hc]

/-- No positivity or support assumption is needed for sufficiency at every length. -/
theorem all_lengths_sufficient_iff_cubic {Θ : Type*} (p : Θ → Weights) :
    (∀ n, RatioSufficientAt p n) ↔ ∀ θ η, CubicCompatible (p θ) (p η) := by
  constructor
  · intro h θ η
    have hx : (summary (⟨0, 1, 1, 1, 0⟩ : Counts)).n = 3 := rfl
    have hxy : summary (⟨0, 1, 1, 1, 0⟩ : Counts) = summary (⟨1, 0, 0, 0, 2⟩ : Counts) := rfl
    have hc := h 3 θ η _ _ hx hxy
    simpa [CubicCompatible, threeSingletons, equalAndDifferent, likelihood] using hc
  · intro h n θ η x y _ hxy
    exact cross_of_cubic _ _ (h θ η) x y hxy

/-- For ordinary models with positive all-equal probability, the same boundary
classification holds separately at every fixed sample length n >= 3. -/
theorem sufficient_iff_cubic {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, (p θ).a ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    RatioSufficientAt p n ↔ ∀ θ η, CubicCompatible (p θ) (p η) := by
  constructor
  · intro hs θ η
    let z : Counts := ⟨n - 3, 0, 0, 0, 0⟩
    let x := addSingletons z 1
    let y := addEqualDifferent z 1
    have hx : (summary x).n = n := by simp only [summary, x, addSingletons, z]; omega
    have hxy : summary x = summary y := by
      ext <;> simp only [summary, x, y, addSingletons, addEqualDifferent, z] <;> omega
    have h := hs θ η x y hx hxy
    change likelihood (p θ) (addSingletons z 1) * likelihood (p η) (addEqualDifferent z 1) =
      likelihood (p η) (addSingletons z 1) * likelihood (p θ) (addEqualDifferent z 1) at h
    rw [likelihood_addSingletons, likelihood_addEqualDifferent,
      likelihood_addSingletons, likelihood_addEqualDifferent, pow_one, pow_one, pow_one, pow_one] at h
    have hpz : likelihood (p θ) z ≠ 0 := by simpa [likelihood, z] using pow_ne_zero (n - 3) (hp θ)
    have hqz : likelihood (p η) z ≠ 0 := by simpa [likelihood, z] using pow_ne_zero (n - 3) (hp η)
    apply mul_left_cancel₀ (mul_ne_zero hpz hqz)
    change (likelihood (p θ) z * likelihood (p η) z) *
      (threeSingletons (p θ) * equalAndDifferent (p η)) =
      (likelihood (p θ) z * likelihood (p η) z) *
      (threeSingletons (p η) * equalAndDifferent (p θ))
    nlinarith only [h]
  · intro h θ η x y _ hxy
    exact cross_of_cubic _ _ (h θ η) x y hxy

end PairwiseInformation
