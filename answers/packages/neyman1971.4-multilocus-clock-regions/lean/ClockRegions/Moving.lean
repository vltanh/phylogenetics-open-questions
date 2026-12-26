module
public import ClockRegions.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

theorem moving_basis (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ)
    (t : ℝ) (w : Fin n → ℝ) (hA : Continuous A) (hb : Continuous b)
    (det : (A t).det ≠ 0) (hw : ∀ k, 0 < w k) (eq : (A t).mulVec w = b t) :
    ∀ᶠ s in 𝓝 t, ∃ v : Fin n → ℝ, (∀ k, 0 < v k) ∧ (A s).mulVec v = b s := by
  let v := fun s => (A s).det⁻¹ • (A s).adjugate.mulVec (b s)
  have hv : ContinuousAt v t :=
    (hA.matrix_det.continuousAt.inv₀ det).smul (hA.matrix_adjugate.matrix_mulVec hb).continuousAt
  have center : v t = w := by
    unfold v
    rw [← eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, inv_smul_smul₀ det]
  have pos : ∀ᶠ s in 𝓝 t, ∀ k, 0 < v s k := by
    apply eventually_all.mpr
    intro k
    have hk : ContinuousAt (fun s => v s k) t := (continuous_apply k).continuousAt.comp hv
    have hkt : 0 < v t k := by rw [center]; exact hw k
    exact hk.eventually (lt_mem_nhds hkt)
  filter_upwards [pos, hA.matrix_det.continuousAt.eventually_ne det] with s hs hd
  refine ⟨v s, hs, ?_⟩
  unfold v
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ hd]

end ClockRegions
