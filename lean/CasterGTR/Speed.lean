module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mean-one mixtures on a common set of speeds

The speed at level j is one plus a symmetric walk of j steps. Its
Laplace transform is exponential in j, even though every level has
the same mean. -/

@[expose] public noncomputable section
open Finset Real Filter Topology Matrix

namespace CasterGTR.Speed

def step (δ : ℝ) (s : Bool) : ℝ := if s then δ else -δ

def speed (δ : ℝ) {j : ℕ} (s : Fin j → Bool) : ℝ :=
  1 + ∑ i, step δ (s i)

def avg (j : ℕ) (F : (Fin j → Bool) → ℝ) : ℝ :=
  (∑ s, F s) / 2^j

theorem avg_const (j : ℕ) (x : ℝ) : avg j (fun _ => x) = x := by
  simp [avg, mul_div_cancel_left₀, show (2:ℝ)^j ≠ 0 by positivity]

/-- Paper `lem:interpolate`. -/
theorem centered (δ : ℝ) (j : ℕ) : avg j (@speed δ j) = 1 := by
  let flip : Equiv.Perm (Fin j → Bool) :=
    ⟨fun s i => !(s i),fun s i => !(s i),by intro s;ext;simp,by intro s;ext;simp⟩
  have h : avg j (fun s => speed δ (flip s)) = avg j (@speed δ j) := by
    exact congrArg (· / 2^j) (Equiv.sum_comp flip (@speed δ j))
  have hs : ∀ s, speed δ (flip s) = 2 - speed δ s := by
    intro s
    have he (i : Fin j) : step δ (flip s i) = -step δ (s i) := by
      change step δ (!(s i)) = _
      cases s i <;> simp [step]
    simp only [speed, he, sum_neg_distrib]
    ring
  have hv := avg_const j 2
  simp only [avg, hs, sum_sub_distrib, sub_div] at h hv ⊢
  linarith

theorem within {δ ε : ℝ} {j : ℕ} (hd : 0 < δ) (he : (j : ℝ) * δ < ε)
    (s : Fin j → Bool) : speed δ s ∈ Set.Ioo (1-ε) (1+ε) := by
  have h : |∑ i, step δ (s i)| < ε := by
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    have heq (i : Fin j) : |step δ (s i)| = δ := by cases s i <;> simp [step,abs_of_pos hd]
    simpa [heq] using he
  unfold speed
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

/-- Paper `lem:interpolate`. -/
theorem laplace (δ c x : ℝ) (j : ℕ) :
    avg j (fun s => c * exp (-(speed δ s * x))) =
      c * exp (-x) * cosh (δ*x)^j := by
  let F : Fin j → Bool → ℝ := fun _ s => exp (-(step δ s * x))
  have h (s : Fin j → Bool) :
      c * exp (-(speed δ s * x)) = c * exp (-x) * ∏ i, F i (s i) := by
    simp only [F, speed, ← Real.exp_sum]
    rw [mul_assoc, ← Real.exp_add]
    simp [add_mul, sum_mul, add_comm]
  simp only [avg, h, ← mul_sum, ← Fintype.prod_sum F]
  simp [F, step,Real.cosh_eq, div_pow, mul_div_assoc,add_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def limit (c x : ι → ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  of fun i j => c i * exp (-x i) * cosh (δ * x i) ^ (Fintype.equivFin ι j).val

/-- Paper `lem:interpolate`. -/
theorem nonsingular {c x : ι → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hc : ∀ i, c i ≠ 0) (hx : ∀ i, 0 ≤ x i) (hs : Function.Injective x) :
    IsUnit (limit c x δ).det := by
  let e := Fintype.equivFin ι
  let z := fun j => cosh (δ * x (e.symm j))
  have hz : Function.Injective z := by
    intro i j h
    exact e.symm.injective (hs (mul_left_cancel₀ hd.ne' (cosh_injOn
      (mul_nonneg hd.le (hx _)) (mul_nonneg hd.le (hx _)) h)))
  have eq : limit c x δ =
      diagonal (fun i => c i * exp (-x i)) * reindex e.symm e.symm (vandermonde z) := by
    ext i j
    simp [limit, diagonal_mul, reindex_apply, vandermonde_apply, z, e]
  rw [eq, det_mul, det_reindex_self, det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hc i) (exp_pos _).ne')
    (det_vandermonde_ne_zero_iff.mpr hz)

/-- A fixed interior average of the limiting columns can be reproduced
exactly by a positive combination of the nearby columns. Paper `lem:interpolate`. -/
theorem interpolate {L : Matrix ι ι ℝ} (hL : IsUnit L.det)
    {A : ℕ → Matrix ι ι ℝ} (hA : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (L i j)))
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∀ᶠ n in atTop, ∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ A n *ᵥ w = L *ᵥ p := by
  have ht : Tendsto A atTop (𝓝 L) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hA i)
  have hi : ContinuousAt Inv.inv L := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hL.ne_zero
  have hv : Tendsto (fun n => (A n)⁻¹ *ᵥ L *ᵥ p) atTop (𝓝 p) := by
    have hc : Continuous (fun M : Matrix ι ι ℝ => M *ᵥ L *ᵥ p) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    simpa only [Function.comp_def, mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec] using
      hc.continuousAt.tendsto.comp (hi.tendsto.comp ht)
  have hd : Tendsto (fun n => (A n).det) atTop (𝓝 L.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp ht
  filter_upwards [hd.eventually_ne hL.ne_zero, eventually_all.mpr
      (fun i => (tendsto_pi_nhds.mp hv i).eventually (lt_mem_nhds (hp i)))] with n hn hw
  exact ⟨_,hw,by rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), one_mulVec]⟩

end CasterGTR.Speed
