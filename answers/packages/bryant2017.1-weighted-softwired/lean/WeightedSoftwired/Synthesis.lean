module

public import WeightedSoftwired.TreeDefs

@[expose] public section

namespace WeightedSoftwired

variable {A E : Type*}

theorem path_rate {θ : E → ℝ} (h : validRates θ) (P : Finset E) :
    0 ≤ (∏ e ∈ P, θ e) ∧ (∏ e ∈ P, θ e) ≤ 1 :=
  ⟨Finset.prod_nonneg (fun e _ => (h e).1),
    Finset.prod_le_one₀ (fun e _ => (h e).1) (fun e _ => (h e).2)⟩

theorem rate_coordinates (r p : ℝ) (hr : 0 < r) :
    (0 ≤ p ∧ p ≤ 1 / r) ↔ 0 ≤ 1-r*p ∧ 1-r*p ≤ 1 := by
  rw [le_div_iff₀ hr]
  constructor
  · rintro ⟨hp,h⟩
    constructor <;> nlinarith
  · rintro ⟨h₁,h₂⟩
    constructor
    · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ r*p) hr
    · nlinarith

theorem compose_rate (r p q : ℝ) :
    1 - r*(p+q-r*p*q) = (1-r*p)*(1-r*q) := by ring

variable [Fintype A]

theorem alphabet_large (A : Type*) [Fintype A] [Nontrivial A] :
    1 < alphabet A := by
  unfold alphabet
  exact_mod_cast Fintype.one_lt_card (α := A)

theorem unit_nonneg (A : Type*) [Fintype A] : 0 ≤ unitMass A := by
  unfold unitMass alphabet
  positivity

theorem unit_le (A : Type*) [Fintype A] [Nontrivial A] :
    unitMass A ≤ 1 :=
  inv_le_one_of_one_le₀ (alphabet_large A).le

theorem average_const [Nontrivial A] (z : ℝ) :
    average (fun _ : A => z) = z := by
  have h : alphabet A ≠ 0 := ne_of_gt (zero_lt_one.trans (alphabet_large A))
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, unitMass]
  change alphabet A * z * (alphabet A)⁻¹ = z
  field_simp

theorem average_branch [Nontrivial A] (z : ℝ) (f : A → ℝ) :
    average (branch z f) = average f := by
  have hc := average_const (A := A) ((1-z)*average f)
  change (∑ s, (z * f s + (1-z) * average f)) * unitMass A = average f
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, mul_assoc]
  change z * average f + average (fun _ : A => (1-z)*average f) = average f
  rw [hc]
  ring

theorem branch_product [Nontrivial A] (a b : ℝ) (f : A → ℝ) :
    branch a (branch b f) = branch (a*b) f := by
  funext s
  rw [branch, average_branch, branch, branch]
  ring

theorem branch_distribution [DecidableEq A] (p : ℝ) (f : A → ℝ) (s : A) :
    branch (1-alphabet A*p) f s =
      ∑ t, (if s = t then 1-(alphabet A-1)*p else p) * f t := by
  classical
  have hc : ∀ t, (if s = t then 1-(alphabet A-1)*p else p) * f t =
      (if s = t then (1-alphabet A*p)*f t else 0) + p * f t := by
    intro t
    split <;> ring
  simp_rw [hc]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, ← Finset.mul_sum]
  have hpos : 0 < alphabet A := by
    have : Nonempty A := ⟨s⟩
    unfold alphabet
    exact_mod_cast Fintype.card_pos (α := A)
  unfold branch average unitMass
  field_simp
  ring

variable [DecidableEq A]

theorem average_spike (v : A) (k : ℕ) :
    average (spike v k) = unitMass A ^ (k+1) := by
  simp [average, spike, pow_succ]

theorem conditional_nonneg {θ : E → ℝ} (hθ : validRates θ) (T : Display A E) :
    ∀ s, 0 ≤ conditional θ T s := by
  induction T with
  | blank => intro s; simp [conditional]
  | tip a =>
    intro s
    rw [conditional]
    split <;> simp
  | attach l P r il ir =>
    intro s
    have hh := path_rate hθ P
    exact mul_nonneg (il s) (add_nonneg (mul_nonneg hh.1 (ir s))
      (mul_nonneg (sub_nonneg.mpr hh.2)
        (mul_nonneg (Finset.sum_nonneg fun t _ => ir t) (unit_nonneg A))))

theorem pars_exists [Nonempty A] (T : Display A E) : ∃ p, pars T p := by
  classical
  have H : ∃ k s, feasible T s k := by
    induction T with
    | blank => exact ⟨0, Classical.arbitrary A, trivial⟩
    | tip a => exact ⟨0,a,rfl⟩
    | attach l P r il ir =>
      obtain ⟨k, s, hk⟩ := il
      obtain ⟨j, t, hj⟩ := ir
      exact ⟨k+j+delta s t, s, k, j, t, hk, hj, le_rfl⟩
  exact ⟨Nat.find H, Nat.find_spec H, fun s n h => Nat.find_min' H ⟨s, h⟩⟩

end WeightedSoftwired
