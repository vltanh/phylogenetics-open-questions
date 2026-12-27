module

public import NetworkFit.Defs

@[expose] public section

namespace NetworkFit

open scoped BigOperators

theorem mean_mono {Ω : Type} [Fintype Ω] (μ : Law Ω)
    {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean μ f ≤ mean μ g := by
  unfold mean
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem event_mono {Ω : Type} [Fintype Ω] (μ : Law Ω)
    {A B : Ω → Prop} (h : ∀ x, A x → B x) : eventMass μ A ≤ eventMass μ B := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : A x
  · simp [ha, h x ha]
  · simp only [ha, ite_false]
    split_ifs
    · exact μ.nonneg x
    · rfl

theorem marginal_sum {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (μ : Law Ω) (g : Ω → Y) (f : Y → ℝ) :
    (∑ x, μ.mass x * f (g x)) = ∑ y, marginal μ g y * f y := by
  classical
  unfold marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

theorem ratio_mean {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
    (μ : Law Ω) (g : Ω → Y) (a p : Y → ℝ)
    (hp : ∀ y, 0 < p y) (hm : ∀ y, marginal μ g y = p y)
    (ha : ∑ y, a y = 1) :
    mean μ (fun x => a (g x) / p (g x)) = 1 := by
  unfold mean
  rw [marginal_sum μ g (fun y => a y / p y)]
  simp_rw [hm]
  convert ha using 1
  apply Finset.sum_congr rfl
  intro y _
  field_simp [(hp y).ne']

theorem evidence_nonneg {Ω Q : Type} [Fintype Q] (Y : Q → Type)
    (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a p : (q : Q) → Y q → ℝ)
    (hw : ∀ q, 0 ≤ w q) (ha : ∀ q y, 0 ≤ a q y)
    (hp : ∀ q y, 0 < p q y) (x : Ω) :
    0 ≤ evidence Y g w a p x := by
  apply Finset.sum_nonneg
  intro q _
  exact mul_nonneg (hw q) (div_nonneg (ha q _) (hp q _).le)

/-- Linearity uses no independence of different quartet coordinates. -/
theorem evidence_mean {Ω Q : Type} [Fintype Ω] [Fintype Q]
    (Y : Q → Type) [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (μ : Law Ω) (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a p : (q : Q) → Y q → ℝ)
    (hw : ∑ q, w q = 1) (ha : ∀ q, ∑ y, a q y = 1)
    (hp : ∀ q y, 0 < p q y)
    (hm : ∀ q y, marginal μ (g q) y = p q y) :
    mean μ (evidence Y g w a p) = 1 := by
  unfold mean evidence
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ q, ∑ x, μ.mass x * (w q * (a q (g q x) / p q (g q x))))
      = ∑ q, w q * mean μ (fun x => a q (g q x) / p q (g q x)) := by
          apply Finset.sum_congr rfl
          intro q _
          simp only [mean, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = 1 := by
      have ht : ∀ q, mean μ (fun x => a q (g q x) / p q (g q x)) = 1 :=
        fun q => ratio_mean μ (g q) (a q) (p q) (hp q) (hm q) (ha q)
      simp_rw [ht, mul_one]
      exact hw

/-- Finite Markov inequality, proved by pointwise indicator domination. -/
theorem finite_markov {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : mean μ f ≤ 1)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun x => 1 / α ≤ f x) ≤ α := by
  classical
  have hd : eventMass μ (fun x => 1 / α ≤ f x) ≤ α * mean μ f := by
    unfold eventMass mean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    split_ifs with hx
    · have h : 1 ≤ α * f x := by
        simpa [mul_comm] using (div_le_iff₀ hα).mp hx
      nlinarith [mul_le_mul_of_nonneg_left h (μ.nonneg x)]
    · exact mul_nonneg hα.le (mul_nonneg (μ.nonneg x) (hf x))
  exact hd.trans (by nlinarith)

theorem certificate_valid {Ω Q Θ : Type} [Fintype Ω] [Fintype Q]
    (Y : Q → Type) [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (μ : Law Ω) (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a : (q : Q) → Y q → ℝ) (p : Θ → (q : Q) → Y q → ℝ)
    (H : Set Θ) (θ0 : Θ) (hθ : θ0 ∈ H) (C : Ω → ℝ)
    (hc : LowerCertificate H (fun θ => evidence Y g w a (p θ)) C)
    (hw : ∑ q, w q = 1) (ha : ∀ q, ∑ y, a q y = 1)
    (hp : ∀ q y, 0 < p θ0 q y)
    (hm : ∀ q y, marginal μ (g q) y = p θ0 q y)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun x => 1 / α ≤ C x) ≤ α := by
  apply finite_markov μ C hc.1 _ α hα
  calc
    mean μ C ≤ mean μ (evidence Y g w a (p θ0)) :=
      mean_mono μ (hc.2 θ0 hθ)
    _ = 1 := evidence_mean Y μ g w a (p θ0) hw ha hp hm

/-- Average conditional error bounds: training may choose numerators, weights and projections. -/
theorem training_valid {Z Ω : Type} [Fintype Z] [Fintype Ω]
    (ν : Law Z) (μ : Z → Law Ω) (A : Z → Ω → Prop)
    (α : ℝ) (h : ∀ z, eventMass (μ z) (A z) ≤ α) :
    (∑ z, ν.mass z * eventMass (μ z) (A z)) ≤ α := by
  calc
    (∑ z, ν.mass z * eventMass (μ z) (A z)) ≤ ∑ z, ν.mass z * α := by
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (ν.nonneg z)
    _ = α := by rw [← Finset.sum_mul, ν.total, one_mul]

/-- A perfectly dependent pair of individually mean-one factors can have product mean > 1. -/
theorem product_invalid {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r * (1 / r) + (1-r) * 0 = 1 ∧
    r * (1 / r)^2 + (1-r) * 0 = productFailure r ∧
    1 < productFailure r := by
  unfold productFailure
  constructor
  · field_simp; ring
  constructor
  · field_simp
    ring
  · exact (lt_div_iff₀ hr).2 (by nlinarith)

end NetworkFit
