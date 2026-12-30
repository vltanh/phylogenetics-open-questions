module

public import WholeGeneML.Grid

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

lemma range_point {l u x : P → ℝ} (b : covered l u x) : cube x :=
  fun i => ⟨(b.1 i).1.trans (b.2.2.1 i),(b.2.2.2 i).trans (b.2.1 i).2⟩

lemma fixed_draw {p l u a b a' b' : ℝ} (f : l ≤ p) (g : p ≤ u)
    (h : p ∈ Set.Icc (0:ℝ) 1) (A : a ≤ a') (B : b ≤ b') :
    choose p a b ≤ max (choose l a' b') (choose u a' b') := by
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left A h.1)
    (mul_le_mul_of_nonneg_left B (sub_nonneg.mpr h.2)))
  by_cases e : a' ≤ b'
  · apply le_max_of_le_left
    unfold choose
    linarith [mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr e)]
  apply le_max_of_le_right
  unfold choose
  linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (le_of_not_ge e))]

/-- `lem:envelope` Optimizing each occurrence of a draw separately bounds a box of shared parameters. -/
theorem Proof.box {P : Type} (C : Circuit P) (l u x : P → ℝ) (b : covered l u x) :
    C.value x ≤ envelope l u C := by
  have h := range_point b
  induction C with
  | num => exact le_rfl
  | div _ _ a => exact div_le_div_of_nonneg_right a (Nat.cast_nonneg _)
  | plus _ _ a c => exact add_le_add a c
  | times A B a c => exact mul_le_mul a c (nonneg B x h) ((nonneg A x h).trans a)
  | draw i _ _ a c => exact fixed_draw (b.2.2.1 _) (b.2.2.2 _) (h i) a c

/-- `thm:prune` An incumbent above the envelope rules out the whole covered region of a candidate. -/
theorem Proof.exclusion {P : Type} (c r : Candidate P) (l u y : P → ℝ)
    (h : envelope l u c.program < r.score y) (x : P → ℝ) (b : covered l u x)
    (v : c.validAt x) : c.score x < r.score y := by
  rw [Proof.whole_value _ _ v]
  exact (Proof.box _ _ _ _ b).trans_lt h

end
end WholeGeneML
