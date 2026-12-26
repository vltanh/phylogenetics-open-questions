module

public import InversionMoments.Defs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


noncomputable section

/-- Coordinates by marker label, with no consistency constraint between labels. -/
abbrev Order (n : ℕ) := Fin n → Fin n × Bool

def isOrder {n : ℕ} (X : Order n) := Function.Bijective (fun g => (X g).1)

def action {n : ℕ} (s l : ℕ) (p : Fin n) : Fin n :=
  ⟨invertPosition n p.val s l, by
    unfold invertPosition
    split
    · exact Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt p.isLt)
    exact p.isLt⟩

def invert {n : ℕ} (s l : ℕ) (X : Order n) : Order n :=
  fun g => (action s l (X g).1, invertSign n (X g).1 s l (X g).2)

def coordinate {n : ℕ} (k : ℕ) (X : Order n) (g : Fin n) : ℂ :=
  factor (angle n k) (X g).1 (X g).2

def moment {n : ℕ} (k : ℕ) (X Y : Order n) : ℂ :=
  (∑ g, star (coordinate k X g) * coordinate k Y g) / n

def exposure {L : ℕ} (eta : Fin L → ℝ) : ℝ := ∑ j, eta j

def rateFactor {L : ℕ} (n k : ℕ) (eta : Fin L → ℝ) : ℝ :=
  1 - intensity (angle n k) eta / (n * exposure eta)

def uniformStart {n : ℕ} (l : ℕ) (f : Order n → ℂ) (X : Order n) : ℂ :=
  (∑ s ∈ range n, f (invert s l X)) / n

def randomEvent {n L : ℕ} (eta : Fin L → ℝ) (f : Order n → ℂ) (X : Order n) : ℂ :=
  if exposure eta = 0 then f X else
    (∑ j : Fin L, (eta j : ℂ) * uniformStart (j.val+1) f X) / exposure eta

def repeatEvents {n L : ℕ} (eta : Fin L → ℝ) (f : Order n → ℂ) : ℕ → Order n → ℂ
  | 0 => f
  | j+1 => randomEvent eta (repeatEvents eta f j)

def poissonMass (mu : ℝ) (m : ℕ) := Real.exp (-mu) * mu^m / m.factorial

def edge {n L : ℕ} (eta : Fin L → ℝ) (f : Order n → ℂ) (X : Order n) : ℂ :=
  ∑' m : ℕ, (poissonMass (n * exposure eta) m : ℂ) * repeatEvents eta f m X

def along {n L : ℕ} (f : Order n → ℂ) : List (Fin L → ℝ) → Order n → ℂ
  | [] => f
  | eta::tail => edge eta (along f tail)

def pathMean {n L : ℕ} (k : ℕ) (left right : List (Fin L → ℝ)) (X : Order n) : ℂ :=
  along (fun Y => along (moment k Y) right X) left X

end
end InversionMoments
