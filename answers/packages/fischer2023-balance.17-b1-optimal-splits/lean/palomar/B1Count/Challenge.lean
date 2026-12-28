module
public import Mathlib
@[expose] public noncomputable section
namespace B1Count
open scoped BigOperators

def h (n : ℕ) := Nat.log 2 (n-1)
def remainder (n : ℕ) := n-1-2^(h n)
def popcount (n : ℕ) := ((Nat.digits 2 n).filter (· = 1)).length
def freeBits (n : ℕ) := h n-popcount (remainder n)
def allowed (n i j : ℕ) : Prop :=
  (1 ≤ i) ∧ (i ≤ j) ∧ (i + j = n) ∧
    (Nat.lor (i - 1) (j - 1) = 2 ^ h n - 1) ∧
    Nat.land (i - 1) (j - 1) = remainder n

instance allowedDecidable (n i j : ℕ) : Decidable (allowed n i j) := by
  unfold allowed
  infer_instance

def splits (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n/2)).filter (fun i => allowed n i (n-i))

def tail (n k : ℕ) := (n-1)/2^(k-1)
def height (s : ℕ) := if s≤1 then 0 else Nat.log 2 (s-1)+1
def maximum (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc 1 (height n), ((tail n k-tail n (k+1) : ℕ) : ℚ)/k)
    -(1 : ℚ)/height n

/-- Arbitrary no-unary rooted shapes are canonicalized under all child permutations. -/
structure Shape where
  code : List ℕ
  leaves : ℕ
  top : ℕ
  inclusive : ℚ
  binary : Bool
  conforms : Bool
deriving DecidableEq

def leaf : Shape := ⟨[1,0],1,0,0,true,true⟩

open Classical in
def graft (cs : List Shape) : Shape :=
  let n := (cs.map Shape.leaves).sum
  let hgt := 1+(cs.map Shape.top).foldl max 0
  let childrenOK := cs.all Shape.conforms
  let forkOK := match cs with
    | [l,r] => decide (allowed n (min l.leaves r.leaves) (max l.leaves r.leaves))
    | _ => false
  ⟨1::(((cs.map Shape.code).mergeSort (· ≤ ·)).flatten++[0]), n, hgt,
    (cs.map Shape.inclusive).sum+(1 : ℚ)/hgt, cs.length==2 && cs.all Shape.binary,
    childrenOK && forkOK⟩

def shapesAt : ℕ → ℕ → Finset Shape
  | 0,n => if n=1 then {leaf} else ∅
  | k+1,n => by
    classical
    if n=1 then exact {leaf}
    else
      let pool := (Finset.Ico 1 n).biUnion (shapesAt k)
      exact (Finset.Icc 2 n).biUnion fun d =>
        ((Fintype.piFinset (fun _ : Fin d => pool)).image
          (fun c => graft (List.ofFn c))).filter (fun t => t.leaves=n)

def shapes (n : ℕ) := shapesAt n n
def B1 (t : Shape) := t.inclusive-(1 : ℚ)/t.top
def winners (onlyBinary : Bool) (n : ℕ) : Finset Shape := by
  classical
  let all := (shapes n).filter fun t => !onlyBinary || t.binary
  exact all.filter (fun t => ∀ u ∈ all, B1 u ≤ B1 t)

def countTable (g : ℕ → ℕ) : Prop :=
  g 1=1 ∧ ∀ n, 2≤n → g n=∑ i ∈ splits n,
    if 2*i=n then (g i+1).choose 2 else g i*g (n-i)

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def Tree.code : Tree → List ℕ
  | .leaf => [1,0]
  | .fork l r =>
    let a := l.code
    let b := r.code
    1 :: ((if a ≤ b then a++b else b++a)++[0])

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def grammar : Tree → Prop
  | .leaf => True
  | .fork l r => min l.size r.size ∈ splits (l.size+r.size) ∧ grammar l ∧ grammar r

def grammarCount (n : ℕ) : ℕ := by
  classical
  exact (((allTrees n).filter grammar).image Tree.code).card

@[expose] def carry (a b k : ℕ) : ℕ :=
  (a+b+1)/2^k-a/2^k-b/2^k

def Tree.height (t : Tree) : ℕ :=
  Tree.rec 0 (fun _ _ a b => max a b+1) t

def Tree.tailCount (t : Tree) (k : ℕ) : ℕ :=
  Tree.rec 0 (fun l r a b => a+b+if k≤(l.fork r).height then 1 else 0) t

def Tree.internalHeights (t : Tree) : List ℕ :=
  Tree.rec [] (fun l r a b => a++b++[(l.fork r).height]) t

def Tree.score (t : Tree) : ℚ :=
  (t.internalHeights.map (fun k : ℕ => (1:ℚ)/(k:ℚ))).sum-(1:ℚ)/t.height

end B1Count

namespace B1CountChallenge
open B1Count
open scoped BigOperators

theorem split_count (n : ℕ) (hn : 2≤n) :
    (splits n).card = 2^(freeBits n-1) := by
  sorry

theorem total_allocations (d : ℕ) :
    (∑ t ∈ Finset.range (2^d), 2^(d-popcount t)) = 3^d := by
  sorry

theorem count_exists : ∃ g, countTable g := by
  sorry

theorem full_carry_pattern {a b d : ℕ} (ha : a<2^d) (hb : b<2^d) :
    (∀ k, carry a b k = if k≤d then 1 else 0) ↔
      (a ||| b)=2^d-1 := by
  sorry

theorem grammar_count (g : ℕ → ℕ) (hg : countTable g) (n : ℕ) (hn : 1≤n) :
    grammarCount n=g n := by
  sorry

theorem grammar_nine_count : grammarCount 9=5 := by
  sorry

theorem grammar_profile (t : Tree) (ht : grammar t) :
    t.height=height t.size ∧ ∀ k, 1≤k → t.tailCount k = tail t.size k := by
  sorry

theorem grammar_value (t : Tree) (ht : grammar t) : t.score = maximum t.size := by
  sorry

theorem value_attained_by_grammar_shape (n : ℕ) (hn : 1≤n) :
    ∃ t ∈ shapes n, t.binary=true ∧ t.conforms=true ∧ B1 t=maximum n := by
  sorry

end B1CountChallenge
