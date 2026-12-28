module

public import SequenceQuartets.Matrices
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [DecidableEq A] [Fintype A] in
theorem cycle_shape (x U V : Matrix A A ℝ) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hU₀ : U ≠ 0) (hV₀ : V ≠ 0) {γ : ℝ} (hγ : 0 < γ) (h1 : γ < 1) :
    cycleMix x U V γ ↔ γ • U ≠ (1-γ) • V := by
  have hpos : 0 < 1-γ := by linarith
  unfold cycleMix doubleMatrix
  rw [add_sub_cancel_left, add_sub_cancel_left]
  constructor
  · exact fun h he => (h.2.2 trivial).2.2 (congrArg (x + ·) he)
  · intro hn
    refine ⟨hU.smul hγ.le, hV.smul hpos.le, fun _ => ⟨?_, ?_, ?_⟩⟩
    · exact fun he => (smul_ne_zero hγ.ne' hU₀) (add_left_cancel (he.trans (add_zero x).symm))
    · exact fun he => (smul_ne_zero hpos.ne' hV₀) (add_left_cancel (he.trans (add_zero x).symm))
    · exact fun he => hn (add_left_cancel he)

omit [DecidableEq A] in
theorem cycle_exception (U V : Matrix A A ℝ) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hU₀ : U ≠ 0) (hV₀ : V ≠ 0) (γ : ℝ) (h : γ • U = (1-γ) • V) :
    γ = V.trace / (U.trace + V.trace) := by
  have hu := lt_of_le_of_ne hU.trace_nonneg (fun he => hU₀ (hU.trace_eq_zero_iff.mp he.symm))
  have hv := lt_of_le_of_ne hV.trace_nonneg (fun he => hV₀ (hV.trace_eq_zero_iff.mp he.symm))
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_smul, smul_eq_mul] at ht
  exact (eq_div_iff (by positivity : U.trace + V.trace ≠ 0)).mpr (by linarith)

end SequenceQuartets
