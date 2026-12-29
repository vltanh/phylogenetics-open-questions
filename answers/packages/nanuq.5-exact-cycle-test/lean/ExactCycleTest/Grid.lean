module

public import ExactCycleTest.Model
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem mem_grid {n : ℕ} {c : Cell} :
    c ∈ grid n ↔ c.1 + c.2 ≤ n := by
  simp only [grid, Finset.mem_sigma, Finset.mem_range]
  omega

theorem obs_total {n : ℕ} {c : Cell} (hc : c ∈ grid n) : (∑ i, obs n c i) = n := by
  rw [Fin.sum_univ_three]
  have hm := mem_grid.mp hc
  norm_num [obs, row]
  omega

theorem obs_surjective (y : Counts) {n : ℕ} (h : (∑ i, y i) = n) :
    (⟨y 0, y 1⟩ : Cell) ∈ grid n ∧ obs n ⟨y 0, y 1⟩ = y := by
  rw [Fin.sum_univ_three] at h
  constructor
  · exact mem_grid.mpr (show y 0 + y 1 ≤ n by omega)
  · funext i
    fin_cases i <;> norm_num [obs, row]; omega

theorem factorial_product {n : ℕ} {c : Cell} (hc : c ∈ grid n) :
    multiplicity n c * (∏ i, (obs n c i).factorial) = n.factorial := by
  rw [Fin.prod_univ_three]
  norm_num [obs, row, multiplicity]
  have h := mem_grid.mp hc
  rw [show n.choose c.1 * (n-c.1).choose c.2 *
      (c.1.factorial*c.2.factorial*(n-c.1-c.2).factorial) =
      n.choose c.1 * c.1.factorial *
      ((n-c.1).choose c.2*c.2.factorial*(n-c.1-c.2).factorial) by ring]
  rw [Nat.choose_mul_factorial_mul_factorial (by omega : c.2 ≤ n-c.1),
    Nat.choose_mul_factorial_mul_factorial (by omega : c.1 ≤ n)]

theorem mass_nonneg (n : ℕ) (p : CF) (c : Cell) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ mass n p c := by
  unfold mass likelihood
  rw [Fin.prod_univ_three]
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  positivity

theorem mass_expand (n : ℕ) (p : CF) :
    (∑ c ∈ grid n, mass n p c) = (∑ i, p i)^n := by
  rw [Fin.sum_univ_three, add_assoc, add_pow]
  unfold grid
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold mass likelihood
  rw [Fin.prod_univ_three]
  norm_num [obs, row, multiplicity]
  ring

theorem mass_total (n : ℕ) (p : CF) (hp : simplex p) :
    (∑ c ∈ grid n, mass n p c) = 1 := by
  rw [mass_expand, hp.2, one_pow]

theorem branch_simplex (i : Axis) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    simplex (branch i x) := by
  constructor
  · intro j
    unfold branch
    split <;> linarith
  · rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [branch] <;> ring

theorem empirical_simplex (n : ℕ) (y : Counts) (hn : 0 < n)
    (hy : (∑ i, y i) = n) : simplex (empirical n y) := by
  constructor
  · intro i
    unfold empirical
    positivity
  · simp only [empirical, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hy]
    exact mul_inv_cancel₀ (by positivity)

theorem empirical_pos (n : ℕ) (y : Counts) (hn : 0 < n) :
    0 < likelihood (empirical n y) y := by
  have h i : 0 < empirical n y i ^ y i := by
    by_cases hz : y i = 0
    · simp [hz]
    · unfold empirical
      positivity
  rw [likelihood, Fin.prod_univ_three]
  exact mul_pos (mul_pos (h _) (h _)) (h _)

theorem simplex_hi {p : CF} (hp : simplex p) (i : Axis) :
    p i ≤ 1 := by
  exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => hp.1 j)
    (Finset.mem_univ i)).trans_eq hp.2

theorem grid_sum {n : ℕ} (f : Cell → ℝ) :
    (∑ c : ↥(grid n), f c) = ∑ c ∈ grid n, f c := by
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach _ _

theorem trinomial_grid (a : ℝ) (n : ℕ) (p : CF) (s : ℝ) :
    trinomialTail a n p s =
      ∑ c ∈ grid n, if ratio a n (obs n c) ≤ s then mass n p c else 0 := by
  unfold grid
  rw [Finset.sum_sigma]
  simp [trinomialTail, obs, mass, multiplicity]

theorem grid_bijection (n : ℕ) (e : Equiv.Perm Axis) (f g : Cell → ℝ)
    (h : ∀ c ∈ grid n, ∀ d ∈ grid n, obs n d = obs n c ∘ e → f c = g d) :
    (∑ c ∈ grid n, f c) = ∑ d ∈ grid n, g d := by
  let move (σ : Equiv.Perm Axis) (c : Cell) : Cell := ⟨obs n c (σ 0), obs n c (σ 1)⟩
  have lift (σ : Equiv.Perm Axis) (c : Cell) (hc : c ∈ grid n) :
      move σ c ∈ grid n ∧ obs n (move σ c) = obs n c ∘ σ := by
    apply obs_surjective (obs n c ∘ σ)
    exact (Equiv.sum_comp σ (obs n c)).trans (obs_total hc)
  have inv (σ : Equiv.Perm Axis) (c : Cell) (hc : c ∈ grid n) :
      move σ.symm (move σ c) = c := by
    unfold move
    have he := (lift σ c hc).2
    unfold move at he
    simp only [he, Function.comp_apply, Equiv.apply_symm_apply]
    norm_num [obs, row]
  apply Finset.sum_bij' (fun c _ => move e c) (fun c _ => move e.symm c)
  · exact fun c hc => (lift _ c hc).1
  · exact fun c hc => (lift _ c hc).1
  · exact inv e
  · exact inv e.symm
  · exact fun c hc => h c hc _ (lift _ c hc).1 (lift _ c hc).2

end ExactCycleTest
