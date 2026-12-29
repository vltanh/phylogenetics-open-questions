module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Multiset.Fold

/-! # Maximum width of rooted phylogenetic tree shapes

A binary tree is a full rooted tree with two children at every internal vertex. A
general rooted tree is an unordered child multiset of cardinality at least two,
or a leaf. We count vertices at exact depth from the root, and the peak is the
maximum of these counts over all depths. Tree order means the number of leaves.

A positive binary width 2j at depth k+1 needs at least 2j plus the binary weight of
2^k−j leaves, subject to j ≤ 2^k. The bound is attained. Its global inversion uses
one descending scan with costs 2^(i+1)−1 for selecting bit i. A cut at a widest
level gives all maximizing trees and accounting for leaf counts under the cut.

For arbitrary rooted trees without unary vertices, the maximal width is the leaf
count. Equality characterizes common leaf depth. Finite unordered child-multiset
enumeration counts every maximizing shape. Recursive evaluation uses two natural
coordinates including a code of the full level profile. It uses only the multiset
of daughter states. The counterexample rules out evaluation from the two daughter
widths and leaf counts alone. As a numerical check, orders 12 and 13 have binary
maximum widths 10 and 12 respectively.

These are unconditional statements. Ordered binary presentations have identical
widths under daughter exchanges. The general rooted representation records the
ambient upper height bound and stores each equidepth shape at its own leaf depth.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace MaximumWidth

/-- Ordered presentations of rooted full binary trees. -/
inductive Binary where
  | leaf
  | fork (left right : Binary)
  deriving DecidableEq, Repr

def leaves : Binary → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def height : Binary → ℕ
  | .leaf => 0
  | .fork a b => max (height a) (height b) + 1

def width : Binary → ℕ → ℕ
  | _, 0 => 1
  | .leaf, _ + 1 => 0
  | .fork a b, k + 1 => width a k + width b k

def peak (t : Binary) : ℕ :=
  (Finset.range (height t + 1)).sup (width t)

-- Binary digit weight.
def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Fewest leaves sufficient for positive width 2j at depth k+1. -/
def levelCost (k j : ℕ) : ℕ := 2*j + weight (2^k-j)

/-- Fewest leaves sufficient for positive width 2j at any positive depth. -/
def widthCost (j : ℕ) : ℕ := levelCost (Nat.clog 2 j) j

def bitCost (m : ℕ) : ℕ := 2*m - weight m

/-- Greedily take each available bit from the top down when its cost fits. -/
def greedy : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b =>
    let charge := 2^(k+1)-1
    if charge ≤ b then 2^k + greedy k (b-charge) else greedy k b

/-- Explicit maximum width for fixed leaf order. -/
def maximum (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    let k := Nat.log 2 n
    2 * max (2^(k-1)) (1 + greedy k (n-k-2))

/-- Replace every subtree rooted at the cut depth by a leaf. -/
def trim : ℕ → Binary → Binary
  | 0, _ => .leaf
  | _+1, .leaf => .leaf
  | h+1, .fork a b => .fork (trim h a) (trim h b)

/-- Leaves strictly above the cut depth. -/
def shallow : ℕ → Binary → ℕ
  | 0, _ => 0
  | _+1, .leaf => 1
  | h+1, .fork a b => shallow h a+shallow h b

/-- Attach one rooted tree at each frontier leaf, leaving shallow leaves fixed. -/
inductive Grafted : ℕ → Binary → List Binary → Binary → Prop where
  | frontier (t : Binary) : Grafted 0 .leaf [t] t
  | shallow (h : ℕ) : Grafted (h+1) .leaf [] .leaf
  | fork {h : ℕ} {p q t u : Binary} {left right : List Binary} :
      Grafted h p left t → Grafted h q right u →
        Grafted (h+1) (.fork p q) (left++right) (.fork t u)

/-- Unordered rooted trees of height at most h, with no unary vertices. -/
def Rooted : ℕ → Type
  | 0 => Unit
  | h+1 => Unit ⊕ {children : Multiset (Rooted h) // 2≤children.card}

def leafCount : (h : ℕ) → Rooted h → ℕ
  | 0, _ => 1
  | _+1, .inl _ => 1
  | h+1, .inr children => (children.val.map (leafCount h)).sum

def generalWidth : (h : ℕ) → Rooted h → ℕ → ℕ
  | _, _, 0 => 1
  | 0, _, _+1 => 0
  | _+1, .inl _, _+1 => 0
  | h+1, .inr children, d+1 => (children.val.map (fun x => generalWidth h x d)).sum

def generalPeak (h : ℕ) (t : Rooted h) : ℕ :=
  (Finset.range (h+1)).sup (generalWidth h t)

def EqualDepth : (h : ℕ) → Rooted h → ℕ → Prop
  | 0, _, d => d=0
  | _+1, .inl _, d => d=0
  | _+1, .inr _, 0 => False
  | h+1, .inr children, d+1 => ∀ child ∈ children.val, EqualDepth h child d

instance rootedDecEq (h : ℕ) : DecidableEq (Rooted h) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ h ih =>
    letI : DecidableEq (Rooted h) := ih
    exact inferInstanceAs (DecidableEq (Unit ⊕ {ms : Multiset (Rooted h) // 2≤ms.card}))

/-- Choose an unordered child bag of arity at least two within a leaf budget. -/
def childBags (h n : ℕ) (candidates : Finset (Rooted h)) :
    Finset {ms : Multiset (Rooted h) // 2≤ms.card} :=
  (Finset.range (n+1)).biUnion fun k =>
    if many : 2≤k then
      ((candidates.sym k).filter fun s : Sym (Rooted h) k =>
        ((s : Multiset (Rooted h)).map (leafCount h)).sum ≤ n).image
          (fun s : Sym (Rooted h) k => ⟨(s : Multiset (Rooted h)), by simpa only [Sym.card_coe] using many⟩)
    else ∅

/-- Enumerate equidepth shapes at precise depth h, with at most n leaves. -/
def layer : (h n : ℕ) → Finset (Rooted h)
  | 0,n => if 1≤n then {()} else ∅
  | h+1,n => (childBags h n (layer h n)).map ⟨Sum.inr, Sum.inr_injective⟩

def layerExact (h n : ℕ) : Finset (Rooted h) :=
  (layer h n).filter fun t => leafCount h t=n

/-- Each maximizer is indexed once at its common leaf depth. -/
def maximizingShapes (n : ℕ) : Finset (Σ h : ℕ, Rooted h) :=
  (Finset.range (Nat.log 2 n+1)).sigma fun h => layerExact h n

/-- Pointwise addition, padding the shorter width profile with zeros. -/
def addProfiles : List ℕ → List ℕ → List ℕ
  | [], v => v
  | x::u, [] => x::u
  | x::u,y::v => (x+y)::addProfiles u v

instance profilesComm : Std.Commutative addProfiles where
  comm := by
    intro u v
    induction u generalizing v with
    | nil => cases v <;> rfl
    | cons x xs ih => cases v <;> simp [addProfiles,Nat.add_comm,ih]

instance profilesAssoc : Std.Associative addProfiles where
  assoc := by
    intro u v w
    induction u generalizing v w with
    | nil => rfl
    | cons x xs ih =>
      cases v <;> cases w <;> simp [addProfiles,Nat.add_assoc,ih]

def sumProfiles (rows : Multiset (List ℕ)) : List ℕ := rows.fold addProfiles []

def profile : (h : ℕ) → Rooted h → List ℕ
  | 0,_ => [1]
  | _+1,.inl _ => [1]
  | h+1,.inr c => 1 :: sumProfiles (c.val.map (profile h))

def encodeProfile : List ℕ → ℕ
  | [] => 0
  | x::xs => Nat.pair x (encodeProfile xs)+1

def decodeProfile : ℕ → List ℕ
  | 0 => []
  | m+1 => (Nat.unpair m).1 :: decodeProfile (Nat.unpair m).2
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le m)

def profilePeak (row : List ℕ) : ℕ := row.foldr max 0

def state (h : ℕ) (t : Rooted h) : ℕ × ℕ :=
  let row := profile h t
  (profilePeak row,encodeProfile row)

def joinStates (children : Multiset (ℕ × ℕ)) : ℕ × ℕ :=
  let row := 1 :: sumProfiles (children.map fun s => decodeProfile s.2)
  (profilePeak row,encodeProfile row)

end MaximumWidth
-- END SHARED DEFINITIONS

namespace MaximumWidthChallenge

open MaximumWidth

theorem level_feasible (n k j : ℕ) (positive : 0<j) :
    (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔ j≤2^k ∧ levelCost k j≤n := by
  sorry

theorem width_feasible (n j : ℕ) (positive : 0<j) :
    (∃ t : Binary, ∃ k : ℕ, leaves t=n ∧ width t (k+1)=2*j) ↔ widthCost j≤n := by
  sorry

theorem feasible_depths (n j k : ℕ) (positive : 0<j) :
    (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔
    Nat.clog 2 j ≤ k ∧ widthCost j + (k - Nat.clog 2 j) ≤ n := by
  sorry

theorem binary_maximum (n : ℕ) (positive : 0<n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n) ∧
      ∀ t : Binary, leaves t=n → peak t≤maximum n := by
  sorry

theorem widthCost_strict : StrictMono widthCost := by
  sorry

theorem maximizing_graft (t : Binary) (n : ℕ) (size : 2≤n) :
    (leaves t=n ∧ peak t=maximum n) ↔
      ∃ (h : ℕ) (pruned : Binary) (grafts : List Binary), 0<h ∧
        Grafted h pruned grafts t ∧ width pruned h=maximum n ∧
        shallow h pruned+(grafts.map leaves).sum=n := by
  sorry

theorem maximizing_graft_at (t : Binary) (n h : ℕ) :
    (leaves t=n ∧ width t h=maximum n) ↔
      ∃ (pruned : Binary) (grafts : List Binary), Grafted h pruned grafts t ∧
        width pruned h=maximum n ∧ shallow h pruned+(grafts.map leaves).sum=n := by
  sorry

theorem maximum_depths (n j k : ℕ) (hj : 0<j) (target : maximum n=2*j) (size : 2≤n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n ∧ width t (k+1)=2*j) ↔
      Nat.clog 2 j≤k ∧ widthCost j+(k-Nat.clog 2 j)≤n := by
  sorry

theorem arbitrary_maximum (n : ℕ) (positive : 0<n) :
    (∃ (h : ℕ) (t : Rooted h), leafCount h t=n ∧ generalPeak h t=n) ∧
      ∀ (h : ℕ) (t : Rooted h), leafCount h t=n → generalPeak h t≤n := by
  sorry

theorem general_peak (h : ℕ) (t : Rooted h) :
    generalPeak h t≤leafCount h t ∧
      (generalPeak h t=leafCount h t ↔ ∃ d≤h, EqualDepth h t d) := by
  sorry

theorem layer_spec (h n : ℕ) (t : Rooted h) :
    t ∈ layer h n ↔ EqualDepth h t h ∧ leafCount h t≤n := by
  sorry

theorem maximizing_shapes_spec (n h : ℕ) (t : Rooted h) :
    (⟨h,t⟩ : Σ h : ℕ, Rooted h) ∈ maximizingShapes n ↔
      EqualDepth h t h ∧ leafCount h t=n := by
  sorry

theorem maximizing_shapes_count (n : ℕ) :
    (maximizingShapes n).card =
      ∑ h ∈ Finset.range (Nat.log 2 n+1), (layerExact h n).card := by
  sorry

theorem width_recursion :
    (∀ (h : ℕ) (t : Rooted h), (state h t).1=generalPeak h t) ∧
    state 0 ()=(1,encodeProfile [1]) ∧
    (∀ h : ℕ, state (h+1) (.inl ())=(1,encodeProfile [1])) ∧
    ∀ (h : ℕ) (c : {ms : Multiset (Rooted h) // 2≤ms.card}),
      state (h+1) (.inr c)=joinStates (c.val.map (state h)) := by
  sorry

theorem no_scalar_recursion :
    ¬ ∃ f : (ℕ×ℕ) → (ℕ×ℕ) → ℕ, ∀ a b : Binary,
        peak (.fork a b)=f (leaves a,peak a) (leaves b,peak b) := by
  sorry

theorem example_maxima : maximum 12=10 ∧ maximum 13=12 := by
  sorry

end MaximumWidthChallenge
