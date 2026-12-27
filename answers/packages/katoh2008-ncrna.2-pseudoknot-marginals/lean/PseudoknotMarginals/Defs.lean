module

public import Mathlib

@[expose] public section

open scoped BigOperators
namespace PseudoknotMarginals

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Matching (n : ℕ) := Finset (Edge n)

def DisjointEnds {n : ℕ} (e f : Edge n) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def Admissible {n : ℕ} (width : ℕ) (weight : ℕ → ℕ → ℚ) (m : Matching n) : Prop :=
  (∀ e ∈ m, e.1.val < e.2.val ∧ e.2.val - e.1.val ≤ width ∧ 0 < weight e.1.val e.2.val) ∧
  (∀ e ∈ m, ∀ f ∈ m, e ≠ f → DisjointEnds e f)

instance {n : ℕ} (width : ℕ) (weight : ℕ → ℕ → ℚ) (m : Matching n) :
    Decidable (Admissible width weight m) := by
  unfold Admissible DisjointEnds
  infer_instance

def ensemble (n width : ℕ) (weight : ℕ → ℕ → ℚ) : Finset (Matching n) :=
  Finset.univ.filter (Admissible width weight)

def matchingWeight {n : ℕ} (weight : ℕ → ℕ → ℚ) (m : Matching n) : ℚ :=
  ∏ e ∈ m, weight e.1.val e.2.val

def partition (n width : ℕ) (weight : ℕ → ℕ → ℚ) : ℚ :=
  ∑ m ∈ ensemble n width weight, matchingWeight weight m

def pairMass {n : ℕ} (width : ℕ) (weight : ℕ → ℕ → ℚ) (e : Edge n) : ℚ :=
  ∑ m ∈ ensemble n width weight, if e ∈ m then matchingWeight weight m else 0

def destinations (n width : ℕ) (weight : ℕ → ℕ → ℚ) (i mask : ℕ) :
    Finset (Option ℕ) :=
  insert none (((Finset.range n).filter fun j =>
    i < j ∧ j - i ≤ width ∧ ¬mask.testBit 0 ∧ ¬mask.testBit (j - i) ∧ 0 < weight i j).image some)

def nextMask (i mask : ℕ) : Option ℕ → ℕ
  | none => mask / 2
  | some j => (mask + 2 ^ (j - i)) / 2

def stepWeight (weight : ℕ → ℕ → ℚ) (i : ℕ) : Option ℕ → ℚ
  | none => 1
  | some j => weight i j

def forward (n width : ℕ) (weight : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, target => if target = 0 then 1 else 0
  | i + 1, target =>
    ∑ source ∈ Finset.range (2 ^ width), ∑ edge ∈ destinations n width weight i source,
      if nextMask i source edge = target then
        forward n width weight i source * stepWeight weight i edge
      else 0

def backward (n width : ℕ) (weight : ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, mask => if mask = 0 then 1 else 0
  | steps + 1, i, mask =>
    ∑ edge ∈ destinations n width weight i mask,
      stepWeight weight i edge * backward n width weight steps (i + 1) (nextMask i mask edge)

def frontPairMass {n : ℕ} (width : ℕ) (weight : ℕ → ℕ → ℚ) (e : Edge n) : ℚ :=
  ∑ mask ∈ Finset.range (2 ^ width),
    if some e.2.val ∈ destinations n width weight e.1.val mask then
      forward n width weight e.1.val mask * weight e.1.val e.2.val *
        backward n width weight (n - e.1.val - 1) (e.1.val + 1)
          (nextMask e.1.val mask (some e.2.val))
    else 0

def fourWay {n m : ℕ} (p : Fin n → Fin n → ℚ) (a : Fin n → Fin m → ℚ)
    (q : Fin m → Fin m → ℚ) (i : Fin n) (k : Fin m) : ℚ :=
  ∑ j : Fin n, ∑ l : Fin m,
    if (j < i ∧ l < k) ∨ (i < j ∧ k < l) then p i j * a j l * q k l else 0

noncomputable def edgeMarginal {n : ℕ} (distribution : Matching n → ℚ) (e : Edge n) : ℚ :=
  ∑ m : Matching n, if e ∈ m then distribution m else 0

def Crosses {n : ℕ} (e f : Edge n) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨
  (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

instance {n : ℕ} (e f : Edge n) : Decidable (Crosses e f) := by
  unfold Crosses
  infer_instance

def crossingMass {n : ℕ} (distribution : Matching n → ℚ) : ℚ :=
  ∑ m : Matching n, if (∃ e ∈ m, ∃ f ∈ m, Crosses e f) then distribution m else 0

def e4 : Edge 4 := (0, 2)
def f4 : Edge 4 := (1, 3)

def cooccur (m : Matching 4) : ℚ :=
  if m = ∅ ∨ m = {e4, f4} then 1 / 2 else 0

def alternate (m : Matching 4) : ℚ :=
  if m = {e4} ∨ m = {f4} then 1 / 2 else 0

def crossingWeights (i j : ℕ) : ℚ :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 3 else 0

def frontierExactStatement (n width : ℕ) (weight : ℕ → ℕ → ℚ) : Prop :=
    0 < partition n width weight ∧
    forward n width weight n 0 = partition n width weight ∧
    ∀ e : Edge n, frontPairMass width weight e = pairMass width weight e

end PseudoknotMarginals
