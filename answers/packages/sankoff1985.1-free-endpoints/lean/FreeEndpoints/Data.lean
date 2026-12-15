module
public import FreeEndpoints.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FreeEndpoints
open Finset
open scoped Classical

variable {r : ℕ}

abbrev Box (r : ℕ) := Fin r → Arc

def boxOf (a b : Positions r) : Box r := fun t => ⟨a t, b t⟩

def inners (p : Arc) : Finset Arc :=
  (((Ioo p.left p.right) ×ˢ (Ioo p.left p.right)).filter
    (fun q => q.1 < q.2)).image fun q => ⟨q.1,q.2⟩

def contract (v : Tables r) : List (Fin r) → Box r → Cost
  | [], x => v.G2 (fun t => (x t).left) (fun t => (x t).right)
  | t :: ts, x => (inners (x t)).inf fun q =>
    contract v ts (Function.update x t q) + v.wrapper t (x t) q.left q.right

def between (i j : Positions r) : Finset (Positions r) :=
  Fintype.piFinset fun t => Ioo (i t) (j t)

def bridge (m : Model r) (v : Tables r) (i w : Positions r) : Cost :=
  (between i w).inf fun p =>
    v.G1 i p + ∑ t, m.gapCharge t (p t + 1) (w t - 1)

def appendLast (m : Model r) (v : Tables r) (i j : Positions r) : Cost :=
  (between i j).inf fun w => bridge m v i w + childWeight m v w j

def rankAt (drop : Arc) (i : ℕ) : ℕ :=
  i - (if drop.left < i then 1 else 0) - (if drop.right < i then 1 else 0)

def project (src : List Arc) (drop : Arc) : List Arc :=
  (src.erase drop).map fun p => ⟨rankAt drop p.left, rankAt drop p.right⟩

def columnOf (drop : Arc) (i : ℕ) : Option ℕ :=
  if i = drop.left ∨ i = drop.right then none else some (rankAt drop i)

def misses (drop keep target : Arc) : Prop :=
  columnOf drop keep.left = some target.left ∧
  columnOf drop keep.right = some target.right ∧
  columnOf keep keep.left = none ∧ columnOf keep keep.right = none

def removal (n : ℕ) (src : List Arc) (p q : Arc) (fold : List Arc) (target : Arc) : Prop :=
  validFold n src ∧ p ∈ src ∧ q ∈ src ∧ p ≠ q ∧
  validFold (n - 2) fold ∧ project src p = fold ∧ project src q = fold ∧
  target ∈ marked fold ∧
  misses p q target ∧ misses q p target ∧
  alignedBox (fun _ => 1) (fun _ => n - 2)
    ((interval 1 n).map fun i (t : Fin 2) => columnOf (if t = 0 then p else q) i)

end FreeEndpoints
