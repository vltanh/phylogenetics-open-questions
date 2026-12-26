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

namespace PairBandsChallenge
open PairBands
open scoped BigOperators

theorem weak_duality {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (z : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain z) :
    (∑ h, x h * gain h) ≤ ∑ e, z e := by sorry

theorem scalar_cap {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ)
    (e : E) (U : ℝ) (away : ∀ h, e ∉ block h)
    (hx : Packed block x) (hz : Covers block gain (fun f => c f-p f))
    (budget : ∑ f, c f ≤ U) :
    c e ≤ U - (∑ f ∈ Finset.univ.erase e, p f) - ∑ h, x h*gain h := by sorry

theorem cell_bound {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain (fun e => c e-p e)) :
    (∑ e, p e) + (∑ h, x h*gain h) ≤ ∑ e, c e := by sorry

theorem exclusion {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ) (U : ℝ)
    (hx : Packed block x) (hz : Covers block gain (fun e => c e-p e))
    (strict : U < (∑ e, p e) + ∑ h, x h*gain h) : U < ∑ e, c e := by sorry

theorem optimal_certificate {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (z : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain z)
    (equal : (∑ h, x h*gain h) = ∑ e, z e) :
    (∀ x' : H → ℝ, Packed block x' → (∑ h, x' h*gain h) ≤ ∑ h, x h*gain h) ∧
    (∀ z' : E → ℝ, Covers block gain z' → (∑ e, z e) ≤ ∑ e, z' e) := by sorry

theorem prefix_suffix («prefix» suffix : Set ℝ) (a b : ℝ)
    (ha : IsLeast «prefix» a) (hb : IsLeast suffix b) :
    IsLeast {x : ℝ | ∃ u ∈ «prefix», ∃ v ∈ suffix, x=u+v} (a+b) := by sorry

theorem scalar_instance : optimum [[false],[true],[false,false],[false,true]] = some 8 ∧
    optimum [[false],[true],[false,true]] = some 4 ∧
    optimum [[false],[false,false]] = some 1 := by sorry

theorem cell_instance :
    let w := [[false],[true],[false,true],[false,true,false]]
    let triple := [[false],[false,true],[false,true,false]]
    let pair := [[false],[false,true,false]]
    optimum w = some 9 ∧ via w 0 3 0 1 = some 10 ∧ optimum triple = some 4 ∧
      via triple 0 2 0 1 = some 6 ∧ optimum pair = some 2 ∧ via pair 0 1 0 1 = some 2 := by sorry

theorem fractional_gap (x y z : ℝ) (hxy : x+y≤1) (hxz : x+z≤1) (hyz : y+z≤1) :
    x+y+z≤3/2 ∧ (1/2:ℝ)+1/2+1/2=3/2 := by sorry

end PairBandsChallenge
