import Mathlib

noncomputable section

open scoped BigOperators

/-!
Definitions for the equal-rates clock-triple model.  The four polynomials are
q^3 times the probability of one *individual* pattern in each equality class.
Counts/weights aggregate all individual patterns in that class.
-/

namespace SymmetricTriples

structure PatternData (α : Type) where
  same : α
  ab : α
  ac : α
  bc : α
  distinct : α
  deriving Repr

inductive Cherry where
  | ab | ac | bc
  deriving DecidableEq, Fintype, Repr

def orient {α : Type} (w : PatternData α) : Cherry → PatternData α
  | .ab => w
  | .ac => ⟨w.same, w.ac, w.ab, w.bc, w.distinct⟩
  | .bc => ⟨w.same, w.bc, w.ac, w.ab, w.distinct⟩

def realData (n : PatternData ℕ) : PatternData ℝ :=
  ⟨n.same, n.ab, n.ac, n.bc, n.distinct⟩

def mass (w : PatternData ℝ) : ℝ :=
  w.same + w.ab + w.ac + w.bc + w.distinct

def sameFactor (q a b : ℝ) : ℝ :=
  1 + (q - 1) * (a ^ 2 + 2 * a * b) + (q - 1) * (q - 2) * a ^ 2 * b

def cherryFactor (q a b : ℝ) : ℝ :=
  1 + (q - 1) * a ^ 2 - 2 * a * b - (q - 2) * a ^ 2 * b

def otherFactor (q a b : ℝ) : ℝ :=
  1 - a ^ 2 + (q - 2) * a * b - (q - 2) * a ^ 2 * b

def distinctFactor (a b : ℝ) : ℝ :=
  1 - a ^ 2 - 2 * a * b + 2 * a ^ 2 * b

def Params (a b : ℝ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a < 1

def ClosedParams (a b : ℝ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a ≤ 1

def score (q : ℝ) (w : PatternData ℝ) (c : Cherry) (a b : ℝ) : ℝ :=
  let v := orient w c
  v.same * Real.log (sameFactor q a b) +
    v.ab * Real.log (cherryFactor q a b) +
    (v.ac + v.bc) * Real.log (otherFactor q a b) +
    v.distinct * Real.log (distinctFactor a b)

def likelihood (q : ℝ) (n : PatternData ℕ) (c : Cherry) (a b : ℝ) : ℝ :=
  let v := orient n c
  sameFactor q a b ^ v.same * cherryFactor q a b ^ v.ab *
    otherFactor q a b ^ (v.ac + v.bc) * distinctFactor a b ^ v.distinct

def IsLogMaximum (q : ℝ) (w : PatternData ℝ) (c : Cherry) (a b : ℝ) : Prop :=
  Params a b ∧ ∀ d x y, Params x y → score q w d x y ≤ score q w c a b

def IsMaximum (q : ℝ) (n : PatternData ℕ) (c : Cherry) (a b : ℝ) : Prop :=
  ClosedParams a b ∧
    ∀ d x y, ClosedParams x y → likelihood q n d x y ≤ likelihood q n c a b

def PositivePairCounts (n : PatternData ℕ) : Prop := 0 < n.ab ∧ 0 < n.ac ∧ 0 < n.bc

def FavoursAB (q : ℝ) (w : PatternData ℝ) : Prop :=
  w.ac < w.ab ∧ w.bc < w.ab ∧ mass w < q * (w.same + w.ab)

def pairAgreement (w : PatternData ℝ) : Cherry → ℝ
  | .ab => w.same + w.ab
  | .ac => w.same + w.ac
  | .bc => w.same + w.bc

/-- Pair coalescence rate `c`, pair decay parameter `r`, and species divergence time `t`. -/
def pairKernel (c r t : ℝ) : ℝ := Real.exp (-r * t) * c / (c + r)

def mixture {ι : Type} [Fintype ι] (weight : ι → ℝ)
    (data : ι → PatternData ℝ) : PatternData ℝ :=
  ⟨∑ i, weight i * (data i).same, ∑ i, weight i * (data i).ab,
    ∑ i, weight i * (data i).ac, ∑ i, weight i * (data i).bc,
    ∑ i, weight i * (data i).distinct⟩

def spectralAgreement {ι : Type} [Fintype ι] (base c : ℝ)
    (weight rate : ι → ℝ) (t : ℝ) : ℝ :=
  base + ∑ i, weight i * pairKernel c (rate i) t

end SymmetricTriples

end
