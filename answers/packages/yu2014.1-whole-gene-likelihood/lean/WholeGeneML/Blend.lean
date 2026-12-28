module

public import WholeGeneML.Core

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

lemma mix_eq (d : ℕ) (a z : ℝ) (b c : ℕ → ℝ) (h : ∀ j ≤ d, b j = c j) :
    mix d b a z = mix d c a z := by
  induction d generalizing b c with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    rw [mix,mix,ih b c (fun j k => h j (by omega))]
    rw [ih (fun j => b (j+1)) (fun j => c (j+1)) (fun j k => h (j+1) (by omega))]

lemma mix_add (d : ℕ) (b c : ℕ → ℝ) (a z : ℝ) :
    mix d (fun i => b i+c i) a z = mix d b a z + mix d c a z := by
  induction d generalizing b c with
  | zero => rfl
  | succ d ih =>
    rw [mix,mix,mix,ih b c,ih (fun j => b (j+1)) (fun j => c (j+1))]
    ring

lemma mix_scale (d : ℕ) (b : ℕ → ℝ) (a z u : ℝ) :
    mix d (fun i => u*b i) a z = u * mix d b a z := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    rw [mix,mix,ih b,ih (fun j => b (j+1))]
    ring

lemma mix_left (d : ℕ) (b : ℕ → ℝ) (a z : ℝ) :
    mix (d+1) (fun i => ((d+1:ℝ)-i)*b i) a z = (d+1:ℝ)*a * mix d b a z := by
  induction d generalizing b with
  | zero => simp [mix]
  | succ d ih =>
    have h : (fun i : ℕ => ((↑(d+1)+1:ℝ)-i)*b i) =
        fun i => ((d+1:ℝ)-i)*b i + b i := by funext; push_cast; ring
    rw [mix,h,mix_add,ih]
    have k : (fun i : ℕ => ((↑(d+1)+1:ℝ)- ↑(i+1))*b (i+1)) =
        fun i => ((d+1:ℝ)-i)*b (i+1) := by funext;push_cast;ring
    rw [k,ih (fun i => b (i+1)),mix]
    push_cast;ring

lemma mix_right (d : ℕ) (b : ℕ → ℝ) (a z : ℝ) :
    mix (d+1) (fun i => i*b (i-1)) a z = (d+1:ℝ)*z * mix d b a z := by
  induction d generalizing b with
  | zero => simp [mix]
  | succ d ih =>
    rw [mix,ih]
    have h : (fun i : ℕ => (↑(i+1):ℝ)*b (i+1-1)) =
        fun i : ℕ => (i:ℝ)*b (i-1+1) + b i := by
      funext i
      cases i with
      | zero => simp
      | succ i => simp only [Nat.add_sub_cancel,Nat.cast_add_one];ring
    rw [h,mix_add,ih (fun i => b (i+1)),mix]
    push_cast;ring

/-- `lem:draw` Repeated draws evaluate the homogeneous Bernstein form on the unit line. -/
theorem Proof.draw_value {P : Type} (x : P → ℝ) (i : P) (d : ℕ) (c : Curve P) :
    (draw i d c).value x = atPoint x d c (x i) := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    rw [draw,Circuit.value,ih,ih]
    unfold atPoint
    rw [mix]
    ring

lemma lift_point (x : P → ℝ) (d : ℕ) (c : Curve P) (z : ℝ) :
    atPoint x (d+1) (liftOnce d c) z = atPoint x d c z := by
  let b : ℕ → ℝ := fun j => (c j).value x
  let f : ℕ → ℝ := fun i => ((d+1:ℝ)-i)*b i
  let g : ℕ → ℝ := fun i => i*b (i-1)
  change mix (d+1) _ (1-z) z = mix d b (1-z) z
  have h (j : ℕ) (l : j ≤ d+1) :
      (liftOnce d c j).value x = (d+1:ℝ)⁻¹*(f j + g j) := by
    simp only [liftOnce,Circuit.value,Nat.cast_sub l,Nat.cast_add_one,f,g,b,div_eq_inv_mul]
  rw [mix_eq _ _ _ _ _ h,mix_scale,mix_add]
  unfold f g
  rw [mix_left,mix_right]
  field_simp
  ring

/-- `lem:elevate` Padding a degree by any number of degree elevations leaves its value unchanged. -/
theorem Proof.elevate {P : Type} (x : P → ℝ) (k d : ℕ) (c : Curve P) (z : ℝ) :
    atPoint x (d+k) (liftMany k d c) z = atPoint x d c z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftMany,Nat.add_succ,lift_point,ih]

lemma mix_zero (d : ℕ) (b : ℕ → ℝ) (z : ℝ) :
    mix d b 0 z = z^d * b d := by
  induction d generalizing b with
  | zero => simp [mix]
  | succ d ih => rw [mix,ih,ih,pow_succ];ring

lemma mix_homogeneous (d : ℕ) (b : ℕ → ℝ) (a z w : ℝ) :
    mix d b (w*a) (w*z) = w^d * mix d b a z := by
  induction d generalizing b with
  | zero => simp [mix]
  | succ d ih => rw [mix,mix,ih,ih,pow_succ];ring

lemma mix_derivative (d : ℕ) (b : ℕ → ℝ) (a z : ℝ) :
    HasDerivAt (fun r => mix (d+1) b r z) ((d+1:ℝ) * mix d b a z) a := by
  induction d generalizing b with
  | zero =>
    simp only [mix,Nat.cast_zero,zero_add,one_mul]
    simpa using (((hasDerivAt_id' a).mul_const (b 0)).add_const (z*b 1))
  | succ d ih =>
    simp only [mix] at *
    have h := ((hasDerivAt_id' a).mul (ih b)).add
      ((ih (fun i => b (i+1))).const_mul z)
    convert h using 1
    push_cast
    ring

end
end WholeGeneML
