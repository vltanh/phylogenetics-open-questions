module

public import IndependentSwitching.ProfileDefs
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Polynomial

abbrev rationalPolys : Subring (Polynomial ℝ) :=
  (mapRingHom (algebraMap ℚ ℝ)).range

theorem rational_X : X ∈ rationalPolys := ⟨X, map_X _⟩

theorem rational_weight (S : Type*) [Fintype S] : C (uniformWeight S) ∈ rationalPolys := by
  refine ⟨C ((Fintype.card S : ℚ)⁻¹), ?_⟩
  change Polynomial.map (algebraMap ℚ ℝ) _ = _
  simp [uniformWeight]

variable {S T : Type*} [Fintype S] [Fintype T]

theorem rational_path (d : S → ℕ) (r : ℕ) : pathPoly d r ∈ rationalPolys :=
  rationalPolys.mul_mem (rational_weight S)
    (rationalPolys.sum_mem (fun _ _ => rationalPolys.pow_mem rational_X _))

theorem rational_elimination (a b n : ℕ) (d : S → ℕ) (e : T → ℕ) :
    (eliminationMatrix a b n d e).det ∈ rationalPolys := by
  rw [Matrix.det_apply']
  refine rationalPolys.sum_mem (fun σ _ =>
    rationalPolys.mul_mem (by simp) (rationalPolys.prod_mem ?_))
  intro i _
  unfold eliminationMatrix
  have hite (p : Prop) [Decidable p] {A : Polynomial ℝ} (hA : A ∈ rationalPolys) :
      (if p then A else 0) ∈ rationalPolys := by split <;> first | exact hA | exact rationalPolys.zero_mem
  split
  · exact rationalPolys.sub_mem (hite _ (rationalPolys.pow_mem rational_X _))
      (rationalPolys.mul_mem (rational_weight T)
        (rationalPolys.sum_mem fun _ _ => hite _ rationalPolys.one_mem))
  · exact rationalPolys.sub_mem (hite _ rationalPolys.one_mem) (hite _ (rational_path _ _))

theorem algebraic_root {P : Polynomial ℝ} (h : P ∈ rationalPolys) (hp : P ≠ 0)
    {x : ℝ} (hx : P.eval x = 0) : IsAlgebraic ℚ x := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    exact hp (hq.symm.trans (map_zero _))
  · change Polynomial.map (algebraMap ℚ ℝ) q = P at hq
    rw [aeval_def, eval₂_eq_eval_map, hq, hx]

end IndependentSwitching
