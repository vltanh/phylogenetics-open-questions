module
public import RandomClippedNJ.Bits
public import RandomClippedNJ.Product
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

private lemma symmetrize (p q x y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (total : p + q = 1) (center : p*x + q*y = 0) :
    p * Real.exp x + q * Real.exp y ≤ Real.cosh (x-y) := by
  have h : 1 ≤ p * Real.exp (-x) + q * Real.exp (-y) := by
    linarith only [center, total, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) hp,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) hq]
  calc
    _ ≤ (p * Real.exp x + q * Real.exp y) * (p * Real.exp (-x) + q * Real.exp (-y)) :=
      le_mul_of_one_le_right (by positivity) h
    _ = p^2 + q^2 + 2*p*q * Real.cosh (x-y) := by
      rw [add_mul, mul_add, mul_add, mul_mul_mul_comm p _ p _, mul_mul_mul_comm p _ q _,
        mul_mul_mul_comm q _ p _, mul_mul_mul_comm q _ q _, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, add_neg_cancel,
        Real.exp_zero, Real.cosh_eq, neg_sub, sub_eq_add_neg, sub_eq_add_neg]
      ring
    _ ≤ (p+q)^2 * Real.cosh (x-y) := by
      linarith only [mul_le_mul_of_nonneg_left (Real.one_le_cosh (x-y))
        (show 0 ≤ p^2 + q^2 by positivity)]
    _ = _ := by rw [total, one_pow, one_mul]

private lemma two_point (p s a c m b : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : |a-c| ≤ b) :
    p * Real.exp (s*(a-m)) + (1-p) * Real.exp (s*(c-m)) ≤
      Real.exp (s*(p*a+(1-p)*c-m)) * Real.exp (s^2*b^2/2) := by
  let u := p*a+(1-p)*c
  have bound := symmetrize p (1-p) (s*(a-u)) (s*(c-u)) hp.1 (sub_nonneg.mpr hp.2)
    (by ring) (by unfold u; ring)
  rw [show s*(a-u) - s*(c-u) = s*(a-c) by ring] at bound
  have cmp : Real.cosh (s*(a-c)) ≤ Real.cosh (s*b) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self b)) (abs_nonneg s)
  have endpt := (bound.trans cmp).trans (Real.cosh_le_exp_half_sq (s*b))
  rw [mul_pow] at endpt
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left endpt (Real.exp_pos (s*(u-m))).le)
  rw [mul_add, mul_left_comm _ p, mul_left_comm _ (1-p), ← Real.exp_add, ← Real.exp_add]
  unfold u
  ring_nf

private lemma mgf_equiv {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (p : J → ℝ) (f : (J → Bool) → ℝ) :
    bitMean (fun i => p (e i)) (fun x => f (e.arrowCongr (Equiv.refl Bool) x)) =
    bitMean p f := by
  unfold bitMean
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro x
  apply congrArg (· * f (e.arrowCongr (Equiv.refl Bool) x))
  unfold bitMass
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.arrowCongr_apply]

private lemma mgf_option {I : Type} [Fintype I] (p : Option I → ℝ)
    (f : (Option I → Bool) → ℝ) :
    bitMean p f = bitMean (fun i => p (some i)) (fun x : I → Bool =>
      p none * f (fun i => i.elim true x) + (1 - p none) * f (fun i => i.elim false x)) := by
  let e : Bool × (I → Bool) ≃ (Option I → Bool) :=
    (Equiv.piOptionEquivProd (β := fun _ : Option I => Bool)).symm
  have eq (b : Bool) (x : I → Bool) : e (b,x) = (fun i : Option I => i.elim b x) := by
    funext i
    cases i <;> rfl
  unfold bitMean
  rw [Subsingleton.elim (fun a b : Option I => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Option I))]
  rw [← e.sum_comp (fun x => bitMass p x * f x), Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have mass (b : Bool) : bitMass p (e (b,x)) =
      (if b then p none else 1 - p none) * bitMass (fun i => p (some i)) x := by
    unfold bitMass
    rw [Fintype.prod_option]
    rfl
  rw [mass, mass, eq, eq]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

theorem bitMGF {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (f : (I → Bool) → ℝ) (b s : ℝ)
    (h : ∀ x y : I → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b) :
    bitMean p (fun x => Real.exp (s * (f x - bitMean p f))) ≤
      Real.exp ((Fintype.card I : ℝ) * s^2 * b^2 / 2) := by
  revert p hp f h
  refine Fintype.induction_empty_option (P := fun A =>
    ∀ (p : A → ℝ), (∀ i, p i ∈ Set.Icc (0:ℝ) 1) → ∀ f : (A → Bool) → ℝ,
      (∀ x y : A → Bool, (∃ i, ∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b) →
      bitMean p (fun x => Real.exp (s * (f x - bitMean p f))) ≤
        Real.exp ((Fintype.card A : ℝ) * s^2 * b^2 / 2))
    ?_ ?_ ?_ I
  · intro A B _ e ih p hp f flip
    let := Fintype.ofEquiv B e.symm
    let E := e.arrowCongr (Equiv.refl Bool)
    have step := ih (fun i => p (e i)) (fun i => hp (e i)) (fun x => f (E x)) (by
      rintro x y ⟨i, h⟩
      refine flip _ _ ⟨e i, fun j hj => ?_⟩
      exact h (e.symm j) (fun eq => hj ((e.symm_apply_eq).mp eq)))
    unfold E at step
    rw [mgf_equiv e p f, mgf_equiv e p (fun x => Real.exp (s * (f x - bitMean p f))),
      Fintype.card_congr e] at step
    exact step
  · intro p _ f _
    simp [bitMean, bitMass]
  · intro A _ ih p hp f flip
    let bit (c : Bool) (x : A → Bool) : Option A → Bool := fun i => i.elim c x
    let g (x : A → Bool) := p none * f (bit true x) + (1 - p none) * f (bit false x)
    let q := fun i => p (some i)
    have hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1 := fun i => hp (some i)
    have step := ih q hq g (by
      rintro x y ⟨i, h⟩
      have hb (c : Bool) : |f (bit c x) - f (bit c y)| ≤ b := by
        refine flip _ _ ⟨some i, fun j hj => ?_⟩
        cases j with
        | none => rfl
        | some j => exact h j (fun eq => hj (congrArg some eq))
      have h₁ := mul_le_mul_of_nonneg_left (hb true) (hp none).1
      have h₂ := mul_le_mul_of_nonneg_left (hb false) (sub_nonneg.mpr (hp none).2)
      rw [← abs_of_nonneg (hp none).1, ← abs_mul, abs_of_nonneg (hp none).1] at h₁
      rw [← abs_of_nonneg (sub_nonneg.mpr (hp none).2), ← abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hp none).2)] at h₂
      unfold g
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂])
    have same : bitMean p f = bitMean q g := mgf_option p f
    rw [same, mgf_option, Fintype.card_option, Nat.cast_add, Nat.cast_one,
      show ((Fintype.card A : ℝ) + 1) * s^2 * b^2 / 2 =
        Fintype.card A * s^2 * b^2 / 2 + s^2*b^2/2 by ring, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le)
    unfold bitMean
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ((bitLaw q hq).1 x)
    refine two_point _ _ _ _ _ _ (hp none) (flip _ _ ⟨none, fun j hj => ?_⟩)
    cases j with
    | none => exact (hj rfl).elim
    | some _ => rfl

end RandomClippedNJ
