module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Data.Rat.Cast.Order

/-! Independent statements for question fischer2023-balance.52.
The target holes below are intentional. No proof-library import is permitted.
Source-reviewed draft; no kernel verification has been performed. -/

@[expose] public section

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

namespace MaximumWidth
def live : Binary → ℕ → ℕ
  | .leaf, _ => 0
  | .fork _ _, 0 => 1
  | .fork a b, k+1 => live a k + live b k

inductive SameShape : Binary → Binary → Prop where
  | leaf : SameShape .leaf .leaf
  | aligned {a b c d : Binary} : SameShape a c → SameShape b d →
      SameShape (.fork a b) (.fork c d)
  | reversed {a b c d : Binary} : SameShape a d → SameShape b c →
      SameShape (.fork a b) (.fork c d)

end MaximumWidth

namespace WidthHeight
open MaximumWidth

/-- Largest possible leaf count at height at most h, with j internal
vertices at depth k. The theorem below assumes k < h. -/
def capacity (h k j : ℕ) : ℕ := 2^k + (2^(h-k)-1)*j

def comb : ℕ → Binary
  | 0 => .leaf
  | e+1 => .fork (comb e) .leaf

/-- Extend one deepest root-to-leaf path by e edges. -/
def stretch : Binary → ℕ → Binary
  | .leaf, e => comb e
  | .fork a b, e =>
      if height b ≤ height a then .fork (stretch a e) b
      else .fork a (stretch b e)

/-- The largest feasible positive frontier order in the height window
2^k < n <= 2^(k+1). The reused greedy algorithm reads k binary positions. -/
def top (k n : ℕ) : ℕ := 1+greedy k (n-k-2)

def binaryRatio (t : Binary) : ℚ := (peak t : ℚ)/(height t : ℚ)

def minimumHeight (n : ℕ) : ℕ := Nat.clog 2 n

def ratioMaximum (n : ℕ) : ℚ :=
  ((2*top (minimumHeight n-1) n : ℕ) : ℚ)/(minimumHeight n : ℚ)

/-- The actual largest depth occupied by a vertex. The type parameter h
is only an ambient height bound and is not used as the denominator. -/
def generalHeight (h : ℕ) (t : Rooted h) : ℕ :=
  (Finset.range (h+1)).sup fun d => if 0<generalWidth h t d then d else 0

def generalRatio (h : ℕ) (t : Rooted h) : ℚ :=
  (generalPeak h t : ℚ)/(generalHeight h t : ℚ)

def profileHeight (row : List ℕ) : ℕ :=
  (Finset.range row.length).sup fun d => if 0<row.getD d 0 then d else 0

def profileRatio (row : List ℕ) : ℚ :=
  (profilePeak row : ℚ)/(profileHeight row : ℚ)

def ratioState (h : ℕ) (t : Rooted h) : ℚ × ℕ :=
  (generalRatio h t,encodeProfile (profile h t))

def joinRatioStates (children : Multiset (ℚ × ℕ)) : ℚ × ℕ :=
  let row := 1 :: sumProfiles (children.map fun s => decodeProfile s.2)
  (profileRatio row,encodeProfile row)

end WidthHeight

namespace WidthHeightChallenge
open MaximumWidth WidthHeight

/-- Theorem 2, supporting height bound. -/
theorem height_add_one_le_leaves (t : Binary) : height t+1 ≤ leaves t := by
  sorry

/-- Theorem 4, supporting capacity bound. -/
theorem leaves_le_height_capacity (t : Binary) : leaves t ≤ 2^(height t) := by
  sorry

/-- Lemma 1, upper capacity. -/
theorem leaf_capacity (t : Binary) (h k : ℕ) (ht : height t≤h) (kh : k<h) :
    leaves t ≤ capacity h k (live t k) := by
  sorry

/-- Lemma 1, allowed split. -/
theorem grow_preserving_frontier (t : Binary) (h k : ℕ)
    (ht : height t≤h) (kh : k<h)
    (room : leaves t < capacity h k (live t k)) :
    ∃ u : Binary, leaves u=leaves t+1 ∧ height t≤height u ∧
      height u≤h ∧ live u k=live t k := by
  sorry

/-- Lemma 1, every intermediate budget. -/
theorem fill_preserving_frontier (t : Binary) (h k extra : ℕ)
    (ht : height t≤h) (kh : k<h) :
    leaves t+extra ≤ capacity h k (live t k) →
    ∃ u : Binary, leaves u=leaves t+extra ∧ height t≤height u ∧
      height u≤h ∧ live u k=live t k := by
  sorry

/-- Theorem 2, necessary depth loss. -/
theorem trim_depth_loss (t : Binary) (d : ℕ) :
    height t+leaves (trim d t) ≤ leaves t+d := by
  sorry

/-- Theorem 2, minimum seed. -/
theorem minimum_frontier_at_height (k j : ℕ) (pos : 0<j) (fits : j≤2^k) :
    ∃ t : Binary, live t k=j ∧ leaves t=levelCost k j ∧ height t=k+1 := by
  sorry

/-- Theorem 2, stretching the seed. -/
theorem stretch_spec (t : Binary) (e : ℕ) :
    leaves (stretch t e)=leaves t+e ∧ height (stretch t e)=height t+e ∧
      ∀ k<height t, live (stretch t e) k=live t k := by
  sorry

/-- Theorem 2, exact feasibility. -/
theorem exact_height_frontier (n h k j : ℕ) (pos : 0<j) (kh : k<h) :
    (∃ t : Binary, leaves t=n ∧ height t=h ∧ width t (k+1)=2*j) ↔
      j≤2^k ∧ levelCost k j+(h-k-1)≤n ∧ n≤capacity h k j := by
  sorry

/-- Lemma 3, feasibility. -/
theorem top_feasible (k n : ℕ) (lo : 2^k<n) :
    0<top k n ∧ top k n≤2^k ∧ levelCost k (top k n)≤n := by
  sorry

/-- Lemma 3, maximality. -/
theorem feasible_le_top (k n j : ℕ) (pos : 0<j) (fits : j≤2^k)
    (budget : levelCost k j≤n) : j≤top k n := by
  sorry

/-- Lemma 3, large frontier. -/
theorem top_large (k n : ℕ) (lo : 2^k<n) : 2^k≤2*top k n := by
  sorry

/-- Lemma 3, height capacity. -/
theorem top_has_capacity (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    n≤capacity (k+1) k (top k n) := by
  sorry

/-- Theorem 4, simultaneous attainment. -/
theorem simultaneous_extrema (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    (∃ t : Binary, leaves t=n ∧ height t=k+1 ∧
      width t (k+1)=2*top k n ∧ peak t=2*top k n) ∧
    ∀ t : Binary, leaves t=n → peak t≤2*top k n ∧ k+1≤height t := by
  sorry

/-- Theorem 4, complete binary maximum. -/
theorem binary_ratio_maximum (n : ℕ) (many : 2≤n) :
    (∃ t : Binary, leaves t=n ∧ binaryRatio t=ratioMaximum n) ∧
    ∀ t : Binary, leaves t=n →
      binaryRatio t≤ratioMaximum n ∧
      (binaryRatio t=ratioMaximum n ↔
        height t=minimumHeight n ∧ peak t=2*top (minimumHeight n-1) n) := by
  sorry

/-- Theorem 4, every maximizer. -/
theorem ratio_eq_iff (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t = ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) ↔
      height t=k+1 ∧ peak t=2*top k n := by
  sorry

/-- Theorem 4, last two levels. -/
theorem ratio_maximizers_last_levels (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t = ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) ↔
      height t=k+1 ∧
        (width t (k+1)=2*top k n ∨ width t k=2*top k n) := by
  sorry

/-- Theorem 4, penultimate restriction. -/
theorem penultimate_peak (k n : ℕ) (lo : 2^k<n) (t : Binary)
    (at : width t k=2*top k n) : 2*top k n=2^k := by
  sorry

/-- Theorem 5, arbitrary trees. -/
theorem arbitrary_ratio_maximum (n : ℕ) (many : 2≤n) :
    (∃ t : Rooted 1, leafCount 1 t=n ∧ generalRatio 1 t=(n : ℚ)) ∧
    ∀ (h : ℕ) (t : Rooted h), leafCount h t=n →
      generalRatio h t≤(n : ℚ) ∧
      (generalRatio h t=(n : ℚ) ↔ EqualDepth h t 1) := by
  sorry

/-- Theorem 5, unique star shape. -/
theorem height_one_iff_star (h : ℕ) (t : Rooted h) (many : 2≤leafCount h t) :
    generalHeight h t=1 ↔ EqualDepth h t 1 := by
  sorry

/-- Theorem 6, symmetric recursion. -/
theorem ratio_recursion (h : ℕ)
    (children : {ms : Multiset (Rooted h) // 2≤ms.card}) :
    ratioState (h+1) (.inr children)=joinRatioStates (children.val.map (ratioState h)) := by
  sorry

/-- Theorem 6, leaf state. -/
theorem ratio_leaf_state (h : ℕ) :
    ratioState (h+1) (.inl ())=(0,encodeProfile [1]) := by
  sorry

/-- Theorem 6, zero ambient bound. -/
theorem ratio_zero_state : ratioState 0 ()=(0,encodeProfile [1]) := by
  sorry

/-- Theorem 6, scalar obstruction. -/
theorem no_summary_recursion :
    ¬ ∃ f : (ℕ×ℕ×ℕ) → (ℕ×ℕ×ℕ) → ℚ, ∀ a b : Binary,
      binaryRatio (.fork a b)=f (leaves a,height a,peak a) (leaves b,height b,peak b) := by
  sorry

/-- Section 1, unlabelled binary shapes. -/
theorem ratio_shape_invariant {a b : Binary} (same : SameShape a b) :
    binaryRatio a=binaryRatio b := by
  sorry

/-- Theorem 6, actual height. -/
theorem profile_reports_height (h : ℕ) (t : Rooted h) :
    profileHeight (profile h t)=generalHeight h t := by
  sorry

/-- Theorem 6, requested statistic. -/
theorem profile_reports_ratio (h : ℕ) (t : Rooted h) :
    profileRatio (profile h t)=generalRatio h t := by
  sorry

end WidthHeightChallenge
