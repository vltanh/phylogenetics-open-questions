module
public import LCSThreshold.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset Filter
open scoped Classical

private lemma cube_avg_equiv {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (f : J → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

private lemma cube_bit_average {I : Type} [Fintype I] (f : (Option I → Bool) → ℝ) :
    avg f = avg (fun x : I → Bool =>
      (f (fun i => i.elim true x) + f (fun i => i.elim false x)) / 2) := by
  let e : Bool × (I → Bool) ≃ (Option I → Bool) :=
    (Equiv.piOptionEquivProd (β := fun _ : Option I => Bool)).symm
  rw [← cube_avg_equiv e f]
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool,
    ← sum_div, sum_add_distrib, div_div, Nat.cast_mul, Nat.cast_ofNat]
  have eq (b : Bool) (x : I → Bool) : e (b,x) = (fun i : Option I => i.elim b x) := by
    funext i
    cases i <;> rfl
  simp only [eq]

private lemma cube_two_point (s a b m : ℝ) (h : |a-b| ≤ 1) :
    (Real.exp (s*(a-m)) + Real.exp (s*(b-m))) / 2 ≤
      Real.exp (s*((a+b)/2-m)) * Real.cosh (s/2) := by
  have bound : Real.cosh (s/2*(a-b)) ≤ Real.cosh (s/2) := by
    rw [Real.cosh_le_cosh, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem cube_mgf {I : Type} [Fintype I] (f : (I → Bool) → ℝ)
    (flip : ∀ x y : I → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    (s : ℝ) :
    avg (fun x => Real.exp (s*(f x - avg f))) ≤
      Real.cosh (s/2) ^ Fintype.card I := by
  revert f
  refine Fintype.induction_empty_option (P := fun A =>
    ∀ f : (A → Bool) → ℝ,
      (∀ x y : A → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1) →
      avg (fun x => Real.exp (s*(f x - avg f))) ≤ Real.cosh (s/2) ^ Fintype.card A)
    ?_ ?_ ?_ I
  · intro A B _ e ih f flip
    let := Fintype.ofEquiv B e.symm
    let E := e.arrowCongr (Equiv.refl Bool)
    have step := ih (fun x => f (E x)) (by
      rintro x y ⟨i, h⟩
      refine flip _ _ ⟨e i, fun j hj => ?_⟩
      exact h (e.symm j) (fun eq => hj ((e.symm_apply_eq).mp eq)))
    rw [cube_avg_equiv E f, cube_avg_equiv E (fun x => Real.exp (s*(f x - avg f))),
      Fintype.card_congr e] at step
    exact step
  · intro f _
    simp [avg]
  · intro A _ ih f flip
    let bit (b : Bool) (x : A → Bool) : Option A → Bool := fun i => i.elim b x
    let g (x : A → Bool) := (f (bit true x) + f (bit false x)) / 2
    have step := ih g (by
      rintro x y ⟨i, h⟩
      have hb (b : Bool) : |f (bit b x) - f (bit b y)| ≤ 1 := by
        refine flip _ _ ⟨some i, fun j hj => ?_⟩
        cases j with
        | none => rfl
        | some j => exact h j (fun eq => hj (congrArg some eq))
      unfold g
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (hb true), abs_le.mp (hb false)])
    have same : avg f = avg g := cube_bit_average f
    rw [Subsingleton.elim (fun a b : Option A => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (Option A))]
    rw [same, cube_bit_average, Fintype.card_option, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Real.cosh_pos _).le)
    unfold avg
    rw [div_mul_eq_mul_div, sum_mul]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
    refine cube_two_point s _ _ _ (flip _ _ ⟨none, fun j hj => ?_⟩)
    cases j with
    | none => exact (hj rfl).elim
    | some _ => rfl

end LCSThreshold
