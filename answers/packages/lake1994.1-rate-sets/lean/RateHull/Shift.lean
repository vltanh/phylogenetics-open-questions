module
public import RateHull.Hull
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

theorem nonsingular {n : ℕ} {c z : Fin n → ℝ} (non : ∀ i, c i ≠ 0)
    (inj : Function.Injective z) : (scaled c z).det ≠ 0 := by
  rw [scaled,Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => non i)
    (Matrix.det_vandermonde_ne_zero_iff.mpr inj)

theorem translated {n : ℕ} (a u : Fin n → ℝ) (s : ℝ) (hs : 0 < s)
    (sep : Function.Injective u) (non : ∀ i, a i ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (law : ∀ i j, A i j = a i * Real.exp (-(u i)*s*j.val)) :
    A.det ≠ 0 := by
  let z := fun i => Real.exp (-(u i)*s)
  have inj : Function.Injective z := by
    intro i j eq
    exact sep (neg_injective (mul_right_cancel₀ hs.ne' (Real.exp_injective eq)))
  have eq : A = scaled a z := by
    ext i j
    rw [law,scaled,Matrix.diagonal_mul,Matrix.vandermonde_apply]
    unfold z
    rw [mul_comm (-(u i)*s),Real.exp_natCast_mul]
  exact eq.symm ▸ nonsingular non inj

theorem adjust {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ)
    (ca : ContinuousAt A 0) (cb : ContinuousAt b 0)
    (det : (A 0).det ≠ 0) (zero : b 0 = 0)
    {ε : ℝ} (bound : 0 < ε) :
    ∀ᶠ t in nhds (0 : ℝ), ∃ x, ‖x‖ < ε ∧ (A t).mulVec x = b t := by
  have cd : ContinuousAt (fun t => (A t).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp ca
  have ci : ContinuousAt (fun t => (A t)⁻¹) 0 := by
    refine (continuousAt_matrix_inv _ ?_).comp ca
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ det
  let x := fun t => ((A t)⁻¹).mulVec (b t)
  have cx : ContinuousAt x 0 :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (ci.prodMk_nhds cb)
  have small : ∀ᶠ t in nhds (0 : ℝ), ‖x t‖ < ε :=
    cx.norm.tendsto.eventually_lt_const (by simpa [x,zero] using bound)
  filter_upwards [small,cd.eventually_ne det] with t sm ht
  refine ⟨x t,sm,?_⟩
  unfold x
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
    Matrix.one_mulVec]

theorem common {n : ℕ} {T : Type} [Finite T]
    (A : T → ℝ → Matrix (Fin n) (Fin n) ℝ) (b : T → ℝ → Fin n → ℝ)
    (ca : ∀ i, ContinuousAt (A i) 0) (cb : ∀ i, ContinuousAt (b i) 0)
    (det : ∀ i, (A i 0).det ≠ 0) (zero : ∀ i, b i 0 = 0)
    {ε : ℝ} (bound : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ ∀ i, ∃ x, ‖x‖ < ε ∧ (A i t).mulVec x = b i t := by
  have h : ∀ᶠ t in nhds (0 : ℝ), ∀ i, ∃ x, ‖x‖ < ε ∧ (A i t).mulVec x = b i t :=
    Filter.eventually_all.mpr fun i => adjust _ _ (ca i) (cb i) (det i) (zero i) bound
  have q := (h.and (gt_mem_nhds bound)).filter_mono (nhdsWithin_le_nhds
    (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,⟨ht,lt⟩,pos⟩ := (q.and self_mem_nhdsWithin).exists
  exact ⟨t,pos,lt,ht⟩

end RateHull
