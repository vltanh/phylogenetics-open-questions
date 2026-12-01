module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace PairBands
open scoped BigOperators

def Packed {E H : Type*} [Fintype H] [DecidableEq E] (block : H → Finset E)
    (x : H → ℝ) : Prop :=
  (∀ h, 0 ≤ x h) ∧ ∀ e, (∑ h, if e ∈ block h then x h else 0) ≤ 1

def Covers {E H : Type*} (block : H → Finset E) (gain : H → ℝ) (z : E → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ ∀ h, gain h ≤ ∑ e ∈ block h, z e

/-- For numerical examples, '-' is represented by none in an alignment column. -/
abbrev Words := List (List Bool)

def column (w : Words) (mask : ℕ) : List (Option Bool) :=
  w.zipIdx.map (fun (s,i) => if mask.testBit i then s.head? else none)

def validStep (w : Words) (mask : ℕ) : Bool :=
  mask != 0 && w.zipIdx.all (fun (s,i) => !mask.testBit i || !s.isEmpty)

def advance (w : Words) (mask : ℕ) : Words :=
  w.zipIdx.map (fun (s,i) => if mask.testBit i then s.tail else s)

def sp : List (Option Bool) → ℕ
  | [] => 0
  | b :: bs => (bs.filter (· != b)).length + sp bs

/-- The fuel bounds the number of nonempty columns. -/
def search : ℕ → Words → Option ℕ
  | 0, w => if w.all List.isEmpty then some 0 else none
  | n+1, w =>
    if w.all List.isEmpty then some 0 else
    ((List.range (2^w.length)).filterMap (fun m =>
      if validStep w m then
        (search n (advance w m)).map (fun cost => sp (column w m) + cost)
      else none)).min?

def optimum (w : Words) := search ((w.map List.length).sum) w
def pathCost (w : Words) (positions : List ℕ) : Option ℕ := do
  let a ← optimum ((w.zip positions).map (fun (s,i) => s.take i))
  let b ← optimum ((w.zip positions).map (fun (s,i) => s.drop i))
  return a+b

def cells : List ℕ → List (List ℕ)
  | [] => [[]]
  | n::ns => (List.range (n+1)).flatMap (fun i => (cells ns).map (i::·))

def via (w : Words) (i j a b : ℕ) :=
  ((cells (w.map List.length)).filterMap (fun v =>
    if v[i]? = some a ∧ v[j]? = some b then pathCost w v else none)).min?

end PairBands
-- END SHARED DEFINITIONS
