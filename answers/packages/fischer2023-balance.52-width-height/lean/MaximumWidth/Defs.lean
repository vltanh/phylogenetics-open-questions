module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Multiset.Fold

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
