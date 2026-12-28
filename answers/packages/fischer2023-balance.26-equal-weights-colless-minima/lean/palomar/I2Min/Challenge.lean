module
public import Mathlib
@[expose] public noncomputable section
namespace I2Min
open scoped BigOperators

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

def toll (i j : ℕ) : ℚ := ((max i j-min i j : ℕ) : ℚ)/(i+j-2 : ℕ)

def Tree.raw : Tree → ℚ
  | .leaf => 0
  | .fork l r => l.raw+r.raw+toll l.size r.size

def Tree.score (t : Tree) : ℚ := t.raw/(t.size-2 : ℕ)

def perfect : ℕ → Tree
  | 0 => .leaf
  | h+1 => .fork (perfect h) (perfect h)

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def isMinimum (t : Tree) : Prop := ∀ u : Tree, u.size=t.size → t.raw≤u.raw

def minimizingCount (n : ℕ) : ℕ := by
  classical
  exact (((allTrees n).filter isMinimum).image Tree.code).card

def unit (N : ℕ) := (Finset.Icc 1 (N-2)).lcm id
def cost (N i j : ℕ) := unit N*(j-i)/(i+j-2)
def price (N : ℕ) (b : ℕ → ℕ) (n i : ℕ) := b i+b (n-i)+cost N i (n-i)

def splits (N : ℕ) (b : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n/2)).filter fun i => price N b n i=b n

def tables (N : ℕ) (b g : ℕ → ℕ) : Prop :=
  b 1=0 ∧ g 1=1 ∧ ∀ n, 2≤n → n≤N →
    (∀ i ∈ Finset.Icc 1 (n/2), b n ≤ price N b n i) ∧
    (splits N b n).Nonempty ∧
    g n=∑ i ∈ splits N b n, if 2*i=n then (g i+1).choose 2 else g i*g (n-i)

def grammar (N : ℕ) (b : ℕ → ℕ) : Tree → Prop
  | .leaf => True
  | .fork l r => min l.size r.size ∈ splits N b (l.size+r.size) ∧
      grammar N b l ∧ grammar N b r

def lowerCertificate (n : ℕ) (x : ℕ → ℚ) : Prop :=
  x 1 = 0 ∧ (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i+j ≤ n → x (i+j) ≤ x i+x j+toll i j)

end I2Min

namespace I2MinChallenge
open I2Min Filter Topology
open scoped BigOperators

theorem table_exists (N : ℕ) (hN : 1 ≤ N) : ∃ b g, tables N b g := by
  sorry

theorem minimum_value (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 3≤n ∧ n≤N) :
    ∃ t : Tree, t.size=n ∧ isMinimum t ∧ t.score=(b n : ℚ)/(unit N*(n-2) : ℕ) := by
  sorry

theorem all_minimizers (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (t : Tree)
    (hn : t.size≤N) : isMinimum t ↔ grammar N b t := by
  sorry

theorem minimizer_count (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 1≤n ∧ n≤N) :
    minimizingCount n=g n := by
  sorry

theorem certificates (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 1≤n ∧ n≤N) :
    lowerCertificate n (fun s => (b s : ℚ)/unit N) ∧
    ∀ x, lowerCertificate n x → ∀ t : Tree, t.size=n → x n≤t.raw := by
  sorry

theorem imperfect_bound (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    (t.size : ℚ)/(3*(t.size-2) : ℕ) ≤ t.raw := by
  sorry

theorem imperfect_equality (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    t.raw=(t.size : ℚ)/(3*(t.size-2) : ℕ) ↔
      ∃ k, t.code=(Tree.fork (perfect k) (perfect (k+1))).code := by
  sorry

theorem odd_bound (t : Tree) (hn : 3≤t.size) (ho : Odd t.size) : 1≤t.raw := by
  sorry

theorem odd_equality (t : Tree) (hn : 3≤t.size) (ho : Odd t.size) :
    t.raw=1 ↔ ∃ k, t.code=(Tree.fork .leaf (perfect k)).code := by
  sorry

theorem ten_ties : minimizingCount 10=2 ∧
    ∀ t : Tree, t.size=10 → isMinimum t → t.score=3/32 := by
  sorry
end I2MinChallenge
