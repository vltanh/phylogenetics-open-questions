module

public import QuartetCalibration.Defs

@[expose] public section
noncomputable section
namespace QuartetCalibration
open Finset
open scoped NNReal

def separates {n : ℕ} (s : Split n) (a b c d : Fin n) : Prop :=
  (inside s a ∧ inside s b ∧ ¬inside s c ∧ ¬inside s d) ∨
    (¬inside s a ∧ ¬inside s b ∧ inside s c ∧ inside s d)

instance {n : ℕ} (s : Split n) (a b c d : Fin n) : Decidable (separates s a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

def cut {n : ℕ} (s : Split n) (a b : Fin n) : ℝ :=
  if inside s a ↔ inside s b then 0 else 1

def pathDist {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b : Fin n) : ℝ :=
  t a + t b + ∑ s, (w s : ℝ) * cut s a b

def internalWeight {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) : ℝ :=
  ∑ s, if separates s a b c d then (w s : ℝ) else 0

def extract (x y z : ℝ) := max 0 ((max y z - x) / 2)

def fromPairs {n : ℕ} (D : Fin n → Fin n → ℝ) (a b c d : Fin n) :=
  extract (D a b + D c d) (D a c + D b d) (D a d + D b c)

end QuartetCalibration
