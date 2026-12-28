module

public import CycleSpectral.RowCounts

@[expose] public noncomputable section

open Finset

namespace CycleSpectral

variable {d : ℕ} {a b c e i j : Fin d}

open scoped Classical

lemma rotate_injective (d shift : ℕ) :
    Function.Injective (fun i : Fin d => rotateIndex i shift) := by
  intro i j he
  have hm : i.val ≡ j.val [MOD d] :=
    Nat.ModEq.add_right_cancel' shift (congrArg Fin.val he)
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hm

def rowTerm (q : ℝ) (i j a b c e : Fin d) : ℝ :=
  if samePair i j a b ∨ samePair i j c e then 1 - 2*q/3
  else if samePair i j a c ∨ samePair i j a e ∨ samePair i j b c ∨ samePair i j b e
    then q/3 else 0

set_option maxHeartbeats 1300000 in
lemma row_mass (q : ℝ) (i a b c e : Fin d) (ha : a ≠ b) (hb : a ≠ c) (hc : a ≠ e)
    (hd : b ≠ c) (he : b ≠ e) (hf : c ≠ e) :
    ∑ j, rowTerm q i j a b c e =
      if i ∈ ({a,b,c,e} : Finset (Fin d)) then (1 : ℝ) else 0 := by
  by_cases ha' : i = a
  · subst i
    have H (j : Fin d) : rowTerm q a j a b c e =
        (if j = b then 1 - 2*q/3 else 0) + (if j = c then q/3 else 0) +
        (if j = e then q/3 else 0) := by
      unfold rowTerm samePair
      split_ifs <;> grind
    simp only [H,sum_add_distrib]
    simp
    ring
  by_cases hb' : i = b
  · subst i
    have H (j : Fin d) : rowTerm q b j a b c e =
        (if j = a then 1 - 2*q/3 else 0) + (if j = c then q/3 else 0) +
        (if j = e then q/3 else 0) := by
      unfold rowTerm samePair
      split_ifs <;> grind
    simp only [H,sum_add_distrib]
    simp
    ring
  by_cases hc' : i = c
  · subst i
    have H (j : Fin d) : rowTerm q c j a b c e =
        (if j = e then 1 - 2*q/3 else 0) + (if j = a then q/3 else 0) +
        (if j = b then q/3 else 0) := by
      unfold rowTerm samePair
      split_ifs <;> grind
    simp only [H,sum_add_distrib]
    simp
    ring
  by_cases he' : i = e
  · subst i
    have H (j : Fin d) : rowTerm q e j a b c e =
        (if j = c then 1 - 2*q/3 else 0) + (if j = a then q/3 else 0) +
        (if j = b then q/3 else 0) := by
      unfold rowTerm samePair
      split_ifs <;> grind
    simp only [H,sum_add_distrib]
    simp
    ring
  simp [rowTerm,samePair,ha',hb',hc',he']

lemma parent_rows (p : Parameters d) (shift : ℕ) (i : Fin d) :
    ∑ j, parentMatrix p shift i j = ((d-1).choose 3 : ℝ) := by
  let f := fun x : Fin d => rotateIndex x shift
  have hi : Function.Injective f := rotate_injective _ _
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective hi i
  unfold parentMatrix
  rw [sum_comm]
  conv =>
    lhs; arg 2; ext a; rw [sum_comm]; arg 2; ext b; rw [sum_comm]; arg 2; ext c; rw [sum_comm]
  refine (ordered_four_sum _ (fun S => if x ∈ S then 1 else 0) ?_).trans (row_count_triples x)
  intro a b c e
  by_cases h : a < b ∧ b < c ∧ c < e
  · let q := ∏ k : Fin (d - 2), if b.val + shift ≤ k.val + 1 ∧
        k.val + 1 < c.val + shift then p.survival k else 1
    have hh := row_mass q (f x) (f a) (f b) (f c) (f e) (hi.ne (by omega))
      (hi.ne (by omega)) (hi.ne (by omega)) (hi.ne (by omega)) (hi.ne (by omega)) (hi.ne (by omega))
    simp only [parentTerm,h,true_and,↓reduceIte]
    simpa only [mem_insert,mem_singleton,hi.eq_iff] using! hh
  simp [parentTerm,h]

lemma parent_symm (p : Parameters d) (shift : ℕ) (i j : Fin d) :
    parentMatrix p shift i j = parentMatrix p shift j i := by
  have he (x y : Fin d) : samePair i j x y ↔ samePair j i x y := by
    unfold samePair
    tauto
  simp only [parentMatrix,parentTerm,he]

/-- Symmetry follows from the unordered taxon pairs in each parental quartet. -/
theorem symmetric {d : ℕ} (p : Parameters d) : (populationF p).IsSymm := by
  ext i j
  simp only [populationF,Matrix.transpose_apply,Matrix.add_apply,Matrix.smul_apply,
    parent_symm p _ j i]

/-- Every quartet supplies unit mass to each participating row. -/
theorem constant_rows {d : ℕ} (p : Parameters d) (i : Fin d) :
    ∑ j, populationF p i j = ((d-1).choose 3 : ℝ) := by
  simp only [populationF,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,
    ← mul_sum,parent_rows]
  ring

end CycleSpectral
