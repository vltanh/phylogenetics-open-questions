import Mathlib

/-! Independent Palomar challenge. Placeholders occur only here. -/

-- BEGIN SHARED DEFINITIONS
namespace BinaryPhase

open scoped BigOperators

inductive Tree where
  | leaf (state : Bool)
  | fork (left right : Tree)
  deriving Repr

inductive Tag where
  | zero | one | tie
  deriving DecidableEq, Repr

def joinTag : Tag → Tag → Tag
  | .zero, .one => .tie
  | .one, .zero => .tie
  | .tie, b => b
  | a, .tie => a
  | a, _ => a

def charge : Tag → Tag → ℕ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

def penalty : Tag → Bool → ℕ
  | .zero, true => 1
  | .one, false => 1
  | _, _ => 0

def summary : Tree → ℕ × Tag
  | .leaf b => (0, if b then .one else .zero)
  | .fork l r =>
      ( (summary l).1 + (summary r).1 + charge (summary l).2 (summary r).2,
        joinTag (summary l).2 (summary r).2 )

/-- Minimum number of changed edges conditional on the observed parent state.
The two branches of min enumerate the two possible states at the current vertex. -/
def parsimony : Tree → Bool → ℕ
  | .leaf b, s => if b = s then 0 else 1
  | .fork l r, s =>
      min (parsimony l false + parsimony r false + if s = false then 0 else 1)
          (parsimony l true + parsimony r true + if s = true then 0 else 1)

abbrev Parameters : Tree → Type
  | .leaf _ => ℝ
  | .fork l r => ℝ × Parameters l × Parameters r

def Admissible (u : ℝ) : (t : Tree) → Parameters t → Prop
  | .leaf _, p => 0 ≤ p ∧ p ≤ u
  | .fork l r, (p, pl, pr) =>
      (0 ≤ p ∧ p ≤ u) ∧ Admissible u l pl ∧ Admissible u r pr

def mix0 (p x y : ℝ) : ℝ := (1-p)*x + p*y
def mix1 (p x y : ℝ) : ℝ := p*x + (1-p)*y

/-- Actual Markov pruning messages conditional on parent state 0 and 1. -/
def message : (t : Tree) → Parameters t → ℝ × ℝ
  | .leaf false, p => (1-p, p)
  | .leaf true, p => (p, 1-p)
  | .fork l r, (p, pl, pr) =>
      (mix0 p ((message l pl).1 * (message r pr).1)
              ((message l pl).2 * (message r pr).2),
       mix1 p ((message l pl).1 * (message r pr).1)
              ((message l pl).2 * (message r pr).2))

def atState (v : ℝ × ℝ) (s : Bool) : ℝ := if s then v.2 else v.1

/-- The distinguished observed root has the uniform binary distribution. -/
noncomputable def probability (t : Tree) (p : Parameters t) (s : Bool) : ℝ :=
  atState (message t p) s / 2

def GoodCap (u : ℝ) : Prop :=
  0 < u ∧ u ≤ 1/2 ∧ 2*(1-u)^2 ≤ 1

def ZeroRegion (u x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ y ≤ u

def OneRegion (u x y : ℝ) : Prop := ZeroRegion u y x

def TieRegion (u x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 1 ∧ y ≤ 1 ∧ x+y ≤ 2*(1-u)

def Region (tag : Tag) (u x y : ℝ) : Prop :=
  match tag with
  | .zero => ZeroRegion u x y
  | .one => OneRegion u x y
  | .tie => TieRegion u x y

noncomputable def jointLikelihood {ι : Type*} [Fintype ι]
    (trees : ι → Tree) (roots : ι → Bool)
    (params : (i : ι) → Parameters (trees i)) : ℝ :=
  ∏ i, probability (trees i) (params i) (roots i)

def totalParsimony {ι : Type*} [Fintype ι]
    (trees : ι → Tree) (roots : ι → Bool) : ℕ :=
  ∑ i, parsimony (trees i) (roots i)

noncomputable def peakFormula {ι : Type*} [Fintype ι]
    (u : ℝ) (trees : ι → Tree) (roots : ι → Bool) : ℝ :=
  (1/2 : ℝ) ^ Fintype.card ι * u ^ totalParsimony trees roots

end BinaryPhase
-- END SHARED DEFINITIONS

namespace BinaryPhaseChallenge

open BinaryPhase
open scoped BigOperators

/-- Equation (2): conditional Fitch identity. -/
theorem parsimony_summary (t : Tree) (s : Bool) :
    parsimony t s = (summary t).1 + penalty (summary t).2 s := by
  sorry

/-- Theorem 1(a). -/
theorem zero_zero {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : ZeroRegion u X Y) :
    ZeroRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  sorry

/-- Theorem 1(b). -/
theorem zero_tie {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : TieRegion u X Y) :
    ZeroRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  sorry

/-- Theorem 1(c). -/
theorem zero_one {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : ZeroRegion u x y) (hXY : OneRegion u X Y) :
    TieRegion u (mix0 p (x*X) (y*Y) / u) (mix1 p (x*X) (y*Y) / u) := by
  sorry

/-- Theorem 1(d). -/
theorem tie_tie {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u)
    (hxy : TieRegion u x y) (hXY : TieRegion u X Y) :
    TieRegion u (mix0 p (x*X) (y*Y)) (mix1 p (x*X) (y*Y)) := by
  sorry

/-- Theorem 2. -/
theorem normalized_message {u : ℝ} (hu : GoodCap u) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) :
    ∃ x y : ℝ, Region (summary t).2 u x y ∧
      (message t params).1 = u ^ (summary t).1 * x ∧
      (message t params).2 = u ^ (summary t).1 * y := by
  sorry

/-- Theorem 3. -/
theorem message_upper {u : ℝ} (hu : GoodCap u) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) (s : Bool) :
    atState (message t params) s ≤ u ^ parsimony t s := by
  sorry

/-- Theorem 4. -/
theorem exists_message_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (t : Tree) (s : Bool) :
    ∃ params : Parameters t, Admissible u t params ∧
      u ^ parsimony t s ≤ atState (message t params) s := by
  sorry

/-- Theorem 5(a). -/
theorem site_maximum {u : ℝ} (hu : GoodCap u) (t : Tree) (s : Bool) :
    IsGreatest {z : ℝ | ∃ params : Parameters t,
      Admissible u t params ∧ z = probability t params s}
      ((1/2 : ℝ) * u ^ parsimony t s) := by
  sorry

/-- Theorem 5(b). -/
theorem alignment_maximum {ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees : ι → Tree) (roots : ι → Bool) :
    IsGreatest {z : ℝ | ∃ params : (i : ι) → Parameters (trees i),
      (∀ i, Admissible u (trees i) (params i)) ∧
        z = jointLikelihood trees roots params}
      (peakFormula u trees roots) := by
  sorry

/-- Threshold identity. -/
theorem goodCap_iff {u : ℝ} :
    GoodCap u ↔ 1 - Real.sqrt (1/2 : ℝ) ≤ u ∧ u ≤ 1/2 := by
  sorry

/-- Theorem 6: pairwise order. -/
theorem likelihood_order {ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees₁ trees₂ : ι → Tree) (roots : ι → Bool) :
    peakFormula u trees₁ roots ≤ peakFormula u trees₂ roots ↔
      totalParsimony trees₂ roots ≤ totalParsimony trees₁ roots := by
  sorry

/-- Theorem 6: optimizer sets. -/
theorem optimizer_iff {C ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees : C → ι → Tree) (roots : ι → Bool) (c : C) :
    (∀ d, peakFormula u (trees d) roots ≤ peakFormula u (trees c) roots) ↔
      ∀ d, totalParsimony (trees c) roots ≤ totalParsimony (trees d) roots := by
  sorry

end BinaryPhaseChallenge
