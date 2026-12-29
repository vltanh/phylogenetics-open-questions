module

public import SignedParsimony.UniformDefs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def bitGap (a b : Bool) : ℤ := if a = b then 0 else 1

def guide (a b : Color) (second : Bool) : Color :=
  if a = 1 ∧ b = 0 then (if second then 0 else 1) else 2

def best (a b : Color) : Paths := fun rev => if rev then guide b a else guide a b

def pathMin (a b : Color) : ℕ :=
  if a = 2 ∨ b = 2 then 0 else if a = 1 ∧ b = 0 then 1 else 2

lemma path_bound : ∀ a b i j, pathMin a b ≤ corridor a b i j := by decide

lemma repel_bound (a b : Color) (w : Paths) :
    4 - bitGap (bit a) (bit b) ≤ (repel a b w : ℤ) := by
  have h : ∀ a b : Color, 4 - bitGap (bit a) (bit b) ≤
      ((pathMin a b + pathMin b a + (if a = 2 then 4 else 0) +
        (if b = 2 then 4 else 0) : ℕ) : ℤ) := by decide
  refine (h a b).trans ?_
  exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (path_bound a b _ _) (path_bound b a _ _)) _) _

lemma gap_bound : ∀ a b : Color, bitGap (bit a) (bit b) ≤ (gap a b : ℤ) := by decide

lemma repel_best : ∀ a b : Bool,
    (repel (paint a) (paint b) (best (paint a) (paint b)) : ℤ) = 4 - bitGap a b := by decide

lemma gap_best : ∀ a b : Bool, (gap (paint a) (paint b) : ℤ) = bitGap a b := by decide

@[simp] lemma bit_paint (a : Bool) : bit (paint a) = a := by cases a <;> decide

def signedLocal (a b c d : Bool) : ℤ :=
  2 * bitGap a d + (4 - bitGap a c) + (4 - bitGap b d)

lemma local_bound (a b c d : Color) (p q : Paths) :
    signedLocal (bit a) (bit b) (bit c) (bit d) ≤ (localCost a b c d p q : ℤ) := by
  unfold localCost signedLocal
  push_cast
  gcongr
  · exact gap_bound _ _
  · exact repel_bound _ _ _
  · exact repel_bound _ _ _

lemma local_best (a b c d : Bool) :
    (localCost (paint a) (paint b) (paint c) (paint d)
      (best (paint a) (paint c)) (best (paint b) (paint d)) : ℤ) = signedLocal a b c d := by
  simp [localCost,signedLocal,repel_best,gap_best]

end SignedParsimony
