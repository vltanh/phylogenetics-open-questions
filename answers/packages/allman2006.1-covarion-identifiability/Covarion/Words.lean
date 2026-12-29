import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Positive pendant lengths can separate all spectral words simultaneously.
The proof bounds all forbidden slopes when adding one more leaf. -/
namespace Covarion
open scoped BigOperators

private theorem extend_times {W B : Type*} [Fintype W] [Fintype B]
    (u : W → ℝ) (hu : Function.Injective u) (l : B → ℝ) (hl : Function.Injective l) :
    ∃ t : ℝ, 0 < t ∧ Function.Injective (fun p : B × W => t * l p.1 + u p.2) := by
  classical
  let slope (p : (B × B) × (W × W)) :=
    (u p.2.2 - u p.2.1) / (l p.1.1 - l p.1.2)
  let bound := ∑ p, |slope p|
  have hn : 0 ≤ bound := Finset.sum_nonneg (fun p _ => abs_nonneg (slope p))
  refine ⟨bound + 1, by linarith, ?_⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ same
  change (bound + 1) * l a + u x = (bound + 1) * l b + u y at same
  by_cases eq : a = b
  · subst b
    exact Prod.ext rfl (hu (add_left_cancel same))
  · have den : l a - l b ≠ 0 := sub_ne_zero.mpr (hl.ne eq)
    have e : bound + 1 = slope ((a,b),(x,y)) := by
      apply (eq_div_iff den).2
      linarith only [same]
    have hb : |slope ((a,b),(x,y))| ≤ bound :=
      Finset.single_le_sum (f := fun p => |slope p|) (fun p _ => abs_nonneg _) (Finset.mem_univ _)
    exact False.elim (by linarith [le_abs_self (slope ((a,b),(x,y)))])

theorem word_times {B : Type*} [Fintype B] (l : B → ℝ) (hl : Function.Injective l) (q : ℕ) :
    ∃ t : Fin q → ℝ, (∀ i, 0 < t i) ∧
      Function.Injective (fun w : Fin q → B => ∑ i, t i * l (w i)) := by
  classical
  induction q with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun x y _ => funext (fun i => i.elim0)⟩
  | succ q ih =>
    obtain ⟨t, ht, hinj⟩ := ih
    obtain ⟨s, hs, extend⟩ := extend_times (fun w : Fin q → B => ∑ i, t i * l (w i))
      hinj l hl
    refine ⟨Fin.cons s t, Fin.cases hs ht, ?_⟩
    intro x y h
    have e : (x 0, fun i : Fin q => x i.succ) = (y 0, fun i : Fin q => y i.succ) := by
      apply extend
      simpa [Fin.sum_univ_succ] using h
    exact funext (Fin.cases (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e)))

theorem distinct_word_nodes {B : Type*} [Fintype B] (l : B → ℝ) (hl : Function.Injective l)
    (q : ℕ) : ∃ t : Fin q → ℝ, (∀ i, 0 < t i) ∧
      Function.Injective (fun w : Fin q → B => Real.exp (-(∑ i, t i * l (w i)))) := by
  obtain ⟨t, ht, h⟩ := word_times l hl q
  exact ⟨t, ht, fun _ _ e => h (neg_inj.mp (Real.exp_injective e))⟩

end Covarion
