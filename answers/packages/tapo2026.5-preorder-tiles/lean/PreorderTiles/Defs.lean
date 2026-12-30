import Mathlib

namespace PreorderTiles

structure Spine (k d : ℕ) where
  target : Fin k
  ancestor : Fin d ↪ Fin k
  endOf : Fin k → ℕ
  nonempty : ∀ v : Fin k, v.val < endOf v
  targetInside : ∀ (j : Fin d) (x : Fin k), target.val ≤ x.val → x.val < endOf target →
    (ancestor j).val ≤ x.val ∧ x.val < endOf (ancestor j)
  nested : ∀ i j : Fin d, i ≤ j → ∀ x : Fin k,
    (ancestor i).val ≤ x.val → x.val < endOf (ancestor i) →
    (ancestor j).val ≤ x.val ∧ x.val < endOf (ancestor j)
  coversWhenNonempty : ∀ (_ : Fin d) (x : Fin k), ∃ i : Fin d,
    (ancestor i).val ≤ x.val ∧ x.val < endOf (ancestor i)

variable {k d : ℕ}

def Inside (P : Spine k d) (v x : Fin k) : Prop :=
  v.val ≤ x.val ∧ x.val < P.endOf v

-- The original update uses the first ancestor clade containing the counterpart.
def NativeLevel (P : Spine k d) (x : Fin k) (i : Fin d) : Prop :=
  ¬ Inside P P.target x ∧ Inside P (P.ancestor i) x ∧
  ∀ j < i, ¬ Inside P (P.ancestor j) x

def NativeHorizontal (P : Spine k d) (j : Fin d) (x : Fin k) : Prop :=
  ∃ i, NativeLevel P x i ∧ j < i

def ExteriorIntervals (P : Spine k d) (j : Fin d) (x : Fin k) : Prop :=
  x.val < (P.ancestor j).val ∨ P.endOf (P.ancestor j) ≤ x.val

def applyUpdates (initial : Fin k → ℚ) (writes : List (Fin k × ℚ)) : Fin k → ℚ :=
  writes.foldl (fun current write => Function.update current write.1 (current write.1 + write.2))
    initial

def InteriorFragments (sizes : List ℕ) : List ℕ :=
  (sizes.drop 1).take (sizes.length - 2)

def fragmentCount (intervals : List (List ℕ)) : ℕ :=
  (intervals.map List.length).sum

def touchedCount (intervals : List (List ℕ)) : ℕ :=
  (intervals.map List.sum).sum

def rowIncidence {r m : ℕ} (line : Fin r × Fin r → Fin m) (row : Fin r) : ℕ :=
  (Finset.univ.image fun col : Fin r => line (row, col)).card

def colIncidence {r m : ℕ} (line : Fin r × Fin r → Fin m) (col : Fin r) : ℕ :=
  (Finset.univ.image fun row : Fin r => line (row, col)).card

def lineCells {r m : ℕ} (line : Fin r × Fin r → Fin m) (l : Fin m) : ℕ :=
  (Finset.univ.filter fun cell => line cell = l).card

end PreorderTiles
