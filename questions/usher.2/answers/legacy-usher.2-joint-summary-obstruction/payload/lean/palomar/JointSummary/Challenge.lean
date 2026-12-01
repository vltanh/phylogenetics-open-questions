import Mathlib

/-! Definitions for the source-reviewed, uncompiled draft.  The binary
parsimony score is implemented by Fitch recursion; `sankoff` supplies an
independent minimum-over-root-states specification. -/
namespace JointSummary
open scoped BigOperators

abbrev Site (n : ℕ) := Fin n → Bool

def bitSign (b : Bool) : ℤ := if b then -1 else 1
def sign {n : ℕ} (x : Site n) : ℤ := ∏ i, bitSign (x i)
def flipAt {n : ℕ} (i : Fin n) (x : Site n) : Site n :=
  Function.update x i (!(x i))

def evenSum {n : ℕ} (f : Site n → ℤ) : ℤ :=
  ∑ x, if sign x = 1 then f x else 0
def oddSum {n : ℕ} (f : Site n → ℤ) : ℤ :=
  ∑ x, if sign x = -1 then f x else 0
def signedSum {n : ℕ} (f : Site n → ℤ) : ℤ := ∑ x, sign x * f x

def sameOn {n : ℕ} (S : Finset (Fin n)) (x y : Site n) : Prop :=
  ∀ i ∈ S, x i = y i
def localStatistic {n : ℕ} (S : Finset (Fin n)) (f : Site n → ℤ) : Prop :=
  ∀ x y, sameOn S x y → f x = f y

def evenSignature (n : ℕ) : Fin n → Site n → ℤ := fun i pattern =>
  evenSum (fun x => if sameOn (Finset.univ.erase i) x pattern then 1 else 0)
def oddSignature (n : ℕ) : Fin n → Site n → ℤ := fun i pattern =>
  oddSum (fun x => if sameOn (Finset.univ.erase i) x pattern then 1 else 0)

inductive RootSet where
  | zero | one | both
  deriving DecidableEq, Repr

structure Value where
  state : RootSet
  cost : ℤ
  deriving DecidableEq, Repr

def leafValue (b : Bool) : Value := ⟨if b then .one else .zero, 0⟩
def join (x y : Value) : Value :=
  match x.state, y.state with
  | .zero, .one | .one, .zero => ⟨.both, x.cost + y.cost + 1⟩
  | .both, s | s, .both => ⟨s, x.cost + y.cost⟩
  | s, _ => ⟨s, x.cost + y.cost⟩
def step (b : Bool) (x : Value) : Value := join (leafValue b) x

inductive Tree where
  | leaf : Bool → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr
def evaluate : Tree → Value
  | .leaf b => leafValue b
  | .fork t u => join (evaluate t) (evaluate u)

def contains (s : RootSet) (b : Bool) : Bool :=
  match s with
  | .zero => !b
  | .one => b
  | .both => true
def edgeCost (v : Value) (parent : Bool) : ℤ :=
  v.cost + if contains v.state parent then 0 else 1
def change (a b : Bool) : ℤ := if a = b then 0 else 1
def sankoff : Tree → Bool → ℤ
  | .leaf b, p => change b p
  | .fork t u, p =>
    min (sankoff t false + sankoff u false + change false p)
        (sankoff t true + sankoff u true + change true p)
def rootScore (t : Tree) : ℤ := edgeCost (evaluate t) false

/-- Graft a query clade beside the third leaf of one fixed three-reference
backbone.  Its three observed states are zero at every alignment column. -/
def referenceContext (t : Tree) : Tree :=
  .fork (.leaf false) (.fork (.leaf false) (.fork (.leaf false) t))

def combFour (x : Site 4) : Tree :=
  .fork (.leaf (x 0)) (.fork (.leaf (x 1)) (.fork (.leaf (x 2)) (.leaf (x 3))))
def balancedFour (x : Site 4) : Tree :=
  .fork (.fork (.leaf (x 0)) (.leaf (x 1))) (.fork (.leaf (x 2)) (.leaf (x 3)))

def padded (base : Site 4 → Tree) : (k : ℕ) → Site (k + 4) → Tree
  | 0, x => base x
  | k + 1, x => .fork (.leaf (x 0)) (padded base k (Fin.tail x))

def z (v : Value) : ℤ := if v.state = .zero then 1 else 0
def o (v : Value) : ℤ := if v.state = .one then 1 else 0
def a (v : Value) : ℤ := if v.state = .both then 1 else 0

@[ext] structure Stats where
  zero : ℤ
  one : ℤ
  both : ℤ
  cost : ℤ
  deriving DecidableEq, Repr

def statistics {n : ℕ} (weight : Site n → ℤ) (f : Site n → Tree) : Stats :=
  ⟨∑ x, weight x * z (evaluate (f x)),
   ∑ x, weight x * o (evaluate (f x)),
   ∑ x, weight x * a (evaluate (f x)),
   ∑ x, weight x * (evaluate (f x)).cost⟩
def signedStats (base : Site 4 → Tree) (k : ℕ) : Stats :=
  statistics sign (padded base k)
def plainStats (base : Site 4 → Tree) (k : ℕ) : Stats :=
  statistics (fun _ => 1) (padded base k)

def signedStep (s : Stats) : Stats :=
  ⟨s.zero + s.both, -s.one - s.both, s.one - s.zero, s.one - s.zero⟩
def plainStep (s : Stats) : Stats :=
  ⟨s.zero + s.both, s.one + s.both, s.zero + s.one,
   2 * s.cost + s.zero + s.one⟩
def triple (s : Stats) : Stats :=
  ⟨3 * s.zero, 3 * s.one, 3 * s.both, 3 * s.cost⟩

def contrast (k : ℕ) : Site (k + 4) → ℤ := fun x =>
  rootScore (padded balancedFour k x) - rootScore (padded combFour k x)
def evenGap (k : ℕ) : ℤ := evenSum (contrast k)
def oddGap (k : ℕ) : ℤ := oddSum (contrast k)

end JointSummary

namespace JointSummaryChallenge
open JointSummary
open scoped BigOperators

theorem fitch_eq_sankoff (t : Tree) (p : Bool) :
    edgeCost (evaluate t) p = sankoff t p := by sorry

theorem reference_context_score (t : Tree) :
    (evaluate (referenceContext t)).cost = rootScore t := by sorry

theorem histogram_equal {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) (pattern : Site n) :
    evenSum (fun x => if sameOn S x pattern then 1 else 0) =
    oddSum (fun x => if sameOn S x pattern then 1 else 0) := by sorry

theorem signatures_equal (n : ℕ) : evenSignature n = oddSignature n := by sorry

theorem signedStats_succ (base : Site 4 → Tree) (k : ℕ) :
    signedStats base (k + 1) = signedStep (signedStats base k) := by sorry

theorem plainStats_succ (base : Site 4 → Tree) (k : ℕ) :
    plainStats base (k + 1) = plainStep (plainStats base k) := by sorry

theorem base_stats :
    signedStats combFour 0 = ⟨-1, -1, 2, 2⟩ ∧
    signedStats balancedFour 0 = ⟨-3, -3, 6, 2⟩ ∧
    plainStats combFour 0 = ⟨5, 5, 6, 18⟩ ∧
    plainStats balancedFour 0 = ⟨5, 5, 6, 18⟩ := by sorry

theorem rank_reversal (k : ℕ) :
    evenGap k ^ 2 = 1 ∧ oddGap k = -evenGap k ∧
    evenGap k * oddGap k = -1 := by sorry

theorem no_summary_decoder (k : ℕ) :
    ¬∃ decode : (Fin (k + 4) → Site (k + 4) → ℤ) → ℤ,
      decode (evenSignature (k + 4)) = evenGap k ∧
      decode (oddSignature (k + 4)) = oddGap k := by sorry

theorem no_summary_rank_decoder (k : ℕ) :
    ¬∃ decode : (Fin (k + 4) → Site (k + 4) → ℤ) → Prop,
      (decode (evenSignature (k + 4)) ↔ evenGap k < 0) ∧
      (decode (oddSignature (k + 4)) ↔ oddGap k < 0) := by sorry

theorem repeated_rank_reversal (k : ℕ) (m : ℤ) :
    (m * evenGap k) * (m * oddGap k) = -(m ^ 2) := by sorry

end JointSummaryChallenge
