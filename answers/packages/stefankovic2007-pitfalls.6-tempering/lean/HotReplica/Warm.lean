module
public import HotReplica.Projection
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem discard {k : ℕ} {e : ℝ}
    (he' : e ≤ 1) (E : ℕ → ℝ)
    (start : E 0 ≤ k) (step : ∀ n, E (n+1) ≤ (1-e) * E n)
    (n : ℕ) : E n ≤ (1-e)^n * k := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem proposalBound {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
    {k T : ℕ} (good : Set W) (hit : (Fin k → Fin T) → (Fin k → Tree5) → Set W)
    (mass : (Fin k → Tree5) → ℝ) (non : ∀ t, 0 ≤ mass t)
    (cover : ∀ x ∈ good, ∃ a t, Function.Injective a ∧ x ∈ hit a t)
    (iid : ∀ a t, Function.Injective a → μ.real (hit a t) ≤ mass t) :
    μ.real good ≤ (T : ℝ)^k * ∑ t, mass t := by
  let U := fun a t => if Function.Injective a then hit a t else ∅
  have sub : good ⊆ ⋃ a, ⋃ t, U a t := by
    intro x hx
    obtain ⟨a,t,ha,ht⟩ := cover x hx
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨t, by simpa [U,ha]⟩⟩
  calc
    _ ≤ μ.real (⋃ a, ⋃ t, U a t) := measureReal_mono sub
    _ ≤ ∑ a, μ.real (⋃ t, U a t) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Fin k → Fin T, ∑ t : Fin k → Tree5, mass t := by
      refine Finset.sum_le_sum fun a _ => (measureReal_iUnion_fintype_le _).trans ?_
      refine Finset.sum_le_sum fun t _ => ?_
      dsimp [U]
      split
      · exact iid _ _ ‹_›
      · simpa using non t
    _ = _ := by simp

theorem rate {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : J → V →ₗ[ℝ] V) (B : V → V) (l : List J) {e : ℝ}
    (non : 0 < l.length) (he : 0 < e)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (erase : ∀ f, l.foldr (fun i x => H i x) f = 0)
    (res : ∀ i f, ‖B f - e • H i f‖ ≤ (1-e) * ‖f‖)
    (f : V) (norm : ‖f‖ ≤ 1) (n : ℕ) :
    ‖(B^[n]) f‖ ≤ Real.exp (-(n : ℝ) * (e / (2*l.length))) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, neg_add, add_mul, Real.exp_add, mul_comm]
    have hs : contractionFactor e l.length ≤ Real.exp (-1 * (e / (2*l.length))) := by
      unfold contractionFactor
      linarith [Real.add_one_le_exp (-1 * (e / (2*l.length)))]
    exact (contract H B l non he decomp comm erase res _).trans
      (mul_le_mul hs ih (norm_nonneg _) (Real.exp_pos _).le)

end HotReplica
