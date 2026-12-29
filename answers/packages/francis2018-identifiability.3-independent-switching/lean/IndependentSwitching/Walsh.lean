module

public import IndependentSwitching.WalshDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Finset Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem bit_orthogonal (a b : Bool) :
    ∑ x, signedBit a x * signedBit b x = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [signedBit]

/-- `lem:walsh` Boolean characters are orthogonal for the counting measure. -/
theorem walsh_orthogonal (a b : I → Bool) :
    ∑ x, walsh a x * walsh b x =
      if a = b then (2:ℝ) ^ Fintype.card I else 0 := by
  simp only [walsh,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i x => signedBit (a i) x * signedBit (b i) x)]
  simp only [bit_orthogonal]
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem bit_walsh (p : ℝ) (u x : Bool) :
    ∑ y, bitTransition p x y * signedBit u y =
      (if u then 1-2*p else 1) * signedBit u x := by
  cases u <;> cases x <;> simp [bitTransition,signedBit] <;> ring

/-- `lem:walsh` Each character has eigenvalue equal to the selected product of biases. -/
theorem walsh_eigenvalue (p : I → ℝ) (a x : I → Bool) :
    ∑ y, cubeTransition p x y * walsh a y = biasProduct p a * walsh a x := by
  simp only [cubeTransition,walsh,biasProduct,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool)
    (fun i y => bitTransition (p i) (x i) y * signedBit (a i) y)]
  simp only [bit_walsh]

omit [DecidableEq I] in
private theorem walsh_comm (a x : I → Bool) : walsh a x = walsh x a := by
  simp only [walsh,signedBit,Bool.and_comm]

omit [DecidableEq I] in
private theorem cube_comm (p : I → ℝ) (x y : I → Bool) :
    cubeTransition p x y = cubeTransition p y x := by
  simp [cubeTransition,bitTransition,eq_comm]

private theorem left_inverse (M : Matrix (I → Bool) (I → Bool) ℝ)
    (hM : ∀ x a, M x a = walsh x a) :
    M * M = (2:ℝ)^Fintype.card I • (1 : Matrix (I → Bool) (I → Bool) ℝ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have h (x : I → Bool) : M a x * M x b = walsh a x * walsh b x := by
    rw [hM,hM,walsh_comm x b]
  simp only [h,walsh_orthogonal]
  split <;> simp

omit [DecidableEq I] in
private theorem right_inverse (e : (I → Bool) ≃ (J → Bool))
    (V : Matrix (I → Bool) (J → Bool) ℝ) (hV : ∀ x b, V x b = walsh b (e x)) :
    V * V.transpose = (2:ℝ)^Fintype.card J • (1 : Matrix (I → Bool) (I → Bool) ℝ) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply,hV]
  have h (b : J → Bool) :
      walsh b (e x) * walsh b (e y) = walsh (e x) b * walsh (e y) b := by
    rw [walsh_comm b,walsh_comm b]
  simp only [h,walsh_orthogonal,e.injective.eq_iff]
  split <;> simp

private theorem transform_eq (W : Matrix (I → Bool) (I → Bool) ℝ)
    (V : Matrix (I → Bool) (J → Bool) ℝ)
    (hW : W * W = (2:ℝ)^Fintype.card I • (1 : Matrix (I → Bool) (I → Bool) ℝ))
    (hV : V * V.transpose = (2:ℝ)^Fintype.card J • (1 : Matrix (I → Bool) (I → Bool) ℝ))
    (P R : Matrix (I → Bool) (I → Bool) ℝ) :
    P = R ↔ W * P * V = W * R * V := by
  constructor
  · intro h
    rw [h]
  · intro h
    have hh := congrArg (fun T => W * T * V.transpose) h
    simp only [← Matrix.mul_assoc,hW,Matrix.smul_mul,Matrix.one_mul] at hh
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hV,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_one] at hh
    exact smul_right_injective _ (by positivity : (2:ℝ)^Fintype.card J ≠ 0)
      (smul_right_injective _ (by positivity : (2:ℝ)^Fintype.card I ≠ 0) hh)

/-- `thm:walsh` The overlap test is equivalent to equality of the transported transition matrices. -/
theorem walsh_equivalence (p : I → ℝ) (q : J → ℝ) (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔ spectralMatch p q e := by
  let W : Matrix (I → Bool) (I → Bool) ℝ := fun a x => walsh a x
  let V : Matrix (I → Bool) (J → Bool) ℝ := fun x b => walsh b (e x)
  let P : Matrix (I → Bool) (I → Bool) ℝ := fun x y => cubeTransition p x y
  let R : Matrix (I → Bool) (I → Bool) ℝ := fun x y => cubeTransition q (e x) (e y)
  have left : W * P = diagonal (biasProduct p) * W := by
    ext a x
    rw [Matrix.mul_apply,Matrix.diagonal_mul]
    have h (y : I → Bool) : W a y * P y x = cubeTransition p x y * walsh a y := by
      unfold W P
      rw [cube_comm p,mul_comm]
    simp only [h,walsh_eigenvalue]
    rfl
  have right : R * V = V * diagonal (biasProduct q) := by
    ext x b
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    have h := Fintype.sum_equiv e (fun y => R x y * V y b)
      (fun z => cubeTransition q (e x) z * walsh b z) (fun _ => rfl)
    rw [h,walsh_eigenvalue,mul_comm]
  have h := transform_eq W V (left_inverse W (fun _ _ => rfl))
    (right_inverse e V (fun _ _ => rfl)) P R
  rw [left,Matrix.mul_assoc,Matrix.mul_assoc,right,← Matrix.mul_assoc W] at h
  have h' : (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔ P = R :=
    ⟨fun he => Matrix.ext he,fun he x y => congrFun (congrFun he x) y⟩
  rw [h',h]
  have hw (a b) : (W * V) a b = overlap e a b := rfl
  constructor
  · intro hm a b hn
    have he := congrFun (congrFun hm a) b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal,hw,mul_comm _ (biasProduct q b)] at he
    exact mul_right_cancel₀ hn he
  · intro he
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal,hw]
    by_cases h0 : overlap e a b = 0
    · simp [h0]
    rw [he a b h0,mul_comm]

end IndependentSwitching
