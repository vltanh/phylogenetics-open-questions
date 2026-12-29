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

end B1Count
