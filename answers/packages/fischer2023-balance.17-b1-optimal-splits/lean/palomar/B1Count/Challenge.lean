module
public import Mathlib
public noncomputable section
namespace B1Count
open scoped BigOperators

def h (n : ℕ) := Nat.log 2 (n-1)
def remainder (n : ℕ) := n-1-2^(h n)
def popcount (n : ℕ) := ((Nat.digits 2 n).filter (· = 1)).length
def freeBits (n : ℕ) := h n-popcount (remainder n)
def allowed (n i j : ℕ) : Prop :=
  1≤i ∧ i≤j ∧ i+j=n ∧ ((i-1) ||| (j-1))=2^(h n)-1 ∧
    ((i-1) &&& (j-1))=remainder n

def splits (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n/2)).filter (fun i => allowed n i (n-i))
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

end B1Count

namespace B1CountChallenge
open B1Count Filter Topology
open scoped BigOperators

theorem maximum_value (n : ℕ) (hn : 1≤n) (b : Bool) :
    ∃ t ∈ winners b n, B1 t=maximum n := by
  sorry

theorem local_digit_rule (n : ℕ) (hn : 1≤n) (t : Shape) (ht : t ∈ shapes n) :
    t ∈ winners false n ↔ t.conforms=true := by
  sorry

theorem all_winners_binary (n : ℕ) (hn : 1≤n) : winners false n = winners true n := by
  sorry

theorem split_count (n : ℕ) (hn : 2≤n) :
    (splits n).card = 2^(freeBits n-1) := by
  sorry

theorem total_allocations (d : ℕ) :
    (∑ t ∈ Finset.range (2^d), 2^(d-popcount t)) = 3^d := by
  sorry

theorem count_exists : ∃ g, countTable g := by
  sorry

theorem exact_count (g : ℕ → ℕ) (hg : countTable g) (n : ℕ) (hn : 1≤n) (b : Bool) :
    (winners b n).card = g n := by
  sorry

theorem nine_leaf_count : (winners false 9).card=5 := by
  sorry
end B1CountChallenge
