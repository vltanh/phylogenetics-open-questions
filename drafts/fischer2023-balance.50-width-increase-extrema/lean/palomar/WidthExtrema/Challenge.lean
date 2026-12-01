module
public import Mathlib

public noncomputable section
namespace WidthExtrema
open scoped BigOperators

/-- Lists give representatives of unordered rooted shapes. Profile statistics are symmetric.
    The separate layer-map model below quotients the orders in the actual shape count. -/
inductive Tree where | node (children : List Tree)
deriving Inhabited

def Tree.kids : Tree → List Tree | .node c => c

def Tree.levelNodes (t : Tree) : ℕ → List Tree
  | 0 => [t]
  | d+1 => (t.levelNodes d).flatMap Tree.kids

def Tree.width (t : Tree) (d : ℕ) := (t.levelNodes d).length
def Tree.forks (t : Tree) (d : ℕ) :=
  ((t.levelNodes d).filter (fun u => !(u.kids.isEmpty))).length

def Tree.Binary (t : Tree) : Prop :=
  ∀ d u, u ∈ t.levelNodes d → u.kids.length = 0 ∨ u.kids.length = 2

def Tree.Valid (t : Tree) : Prop :=
  ∀ d u, u ∈ t.levelNodes d → u.kids.length ≠ 1

def Tree.leaves (t : Tree) : ℕ :=
  ∑ d ∈ Finset.range (sizeOf t+1), ((t.levelNodes d).filter (fun u => u.kids.isEmpty)).length

def Tree.gain (t : Tree) : ℕ :=
  (Finset.range (sizeOf t+1)).sup fun d => t.width (d+1) - t.width d

def prime (j : ℕ) := Nat.nth Nat.Prime j

def Tree.code (t : Tree) : ℕ :=
  ∏ d ∈ Finset.range (sizeOf t+1), (prime d)^(t.width d)

def shiftCode (x : ℕ) : ℕ :=
  ∏ d ∈ Finset.range x, (prime (d+1))^(x.factorization (prime d))

def decodeGain (x : ℕ) : ℕ :=
  (Finset.range x).sup fun d => x.factorization (prime (d+1)) - x.factorization (prime d)

def graftCode (children : List Tree) : ℕ :=
  2 * (children.map (fun t => shiftCode t.code)).prod

def popcount (n : ℕ) : ℕ := ((Nat.digits 2 n).filter (· = 1)).length
def depthNeeded (a : ℕ) : ℕ := if a ≤ 1 then 0 else Nat.log 2 (a-1)+1
def threshold (s : ℕ) : ℕ := 4*s + depthNeeded s - popcount (s-1)
def largestS (n : ℕ) : ℕ :=
  ((Finset.range (n+1)).filter fun s => 1 ≤ s ∧ threshold s ≤ n).sup id

def binaryMax (n : ℕ) : ℕ := if n < 4 then 1 else 2*largestS n

def ancestors (a d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, (a+2^(j+1)-1)/2^(j+1)

abbrev W (h : ℕ) := Fin (h+1) → ℕ
abbrev Maps {h : ℕ} (w : W h) :=
  (i : Fin h) → Fin (w i.succ) → Fin (w i.castSucc)
abbrev Relabellings {h : ℕ} (w : W h) :=
  (i : Fin (h+1)) → Equiv.Perm (Fin (w i))

def childrenAt {h : ℕ} {w : W h} (f : Maps w) (i : Fin h)
    (x : Fin (w i.castSucc)) : ℕ := (Finset.univ.filter (fun y => f i y = x)).card

def mapLeaves {h : ℕ} {w : W h} (f : Maps w) : ℕ :=
  w (Fin.last h) + ∑ i : Fin h,
    (Finset.univ.filter fun x => childrenAt f i x = 0).card

def eligible {h : ℕ} {w : W h} (n : ℕ) (f : Maps w) : Prop :=
  mapLeaves f = n ∧ ∀ i x, childrenAt f i x ≠ 1

def orbit {h : ℕ} {w : W h} (f : Maps w) : Finset (Maps w) := by
  classical
  exact Finset.univ.image fun (p : Relabellings w) (i : Fin h) (x : Fin (w i.succ)) =>
    p i.castSucc (f i ((p i.succ).symm x))

def orbitCount {h : ℕ} (n : ℕ) (w : W h) : ℕ := by
  classical
  exact ((Finset.univ.filter fun f : Maps w => eligible n f).image orbit).card

def profileOK {h : ℕ} (n : ℕ) (w : W h) : Prop :=
  0 < h ∧ w 0 = 1 ∧ (∀ i : Fin h, 2 ≤ w i.succ ∧ w i.succ ≤ n) ∧
    (∑ i, w i) ≤ 2*n-1 ∧ ∀ i : Fin h, w i.succ ≤ w i.castSucc+1

def countByProfiles (n : ℕ) (g : ∀ h, W h → ℚ) : ℚ := by
  classical
  exact ∑ h ∈ Finset.range n, ∑ v : Fin (h+1) → Fin (n+1),
    if profileOK n (fun i => (v i).val) then g h (fun i => (v i).val) else 0

/-- Distinct orbits of a permutation, including singleton cycles. -/
def lengths {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ := by
  classical
  let cycles := Finset.univ.image fun x : Fin n =>
    (Finset.range n.factorial).image fun k => (p ^ k) x
  exact (cycles.val.map Finset.card).sort (· ≤ ·)

def types (n : ℕ) : Finset (List ℕ) := by
  classical
  exact Finset.univ.image (lengths (n := n))

def centralizer (a : List ℕ) : ℕ :=
  ∏ j ∈ a.toFinset, j^(a.count j) * (a.count j).factorial

def transfer (a b : List ℕ) : Polynomial ℚ := by
  classical
  exact ∑ f : Fin b.length → Fin a.length,
    let load := fun i : Fin a.length =>
      ∑ j : Fin b.length, if f j = i then b.get j / a.get i else 0
    if (∀ j, a.get (f j) ∣ b.get j) ∧ (∀ i, load i ≠ 1) then
      Polynomial.C (∏ j : Fin b.length, (a.get (f j) : ℚ)) *
      Polynomial.X^(∑ i : Fin a.length, if load i = 0 then a.get i else 0)
    else 0

def cycleSum {h : ℕ} (n : ℕ) (w : W h) : ℚ := by
  classical
  exact ∑ a ∈ Fintype.piFinset (fun i : Fin (h+1) => types (w i)),
    ((Polynomial.X^(w (Fin.last h)) *
       ∏ i : Fin h, transfer (a i.castSucc) (a i.succ)).coeff n) /
       (∏ i : Fin (h+1), (centralizer (a i) : ℚ))

end WidthExtrema

namespace WidthExtremaChallenge
open WidthExtrema Filter Topology
open scoped BigOperators

theorem graft_code (c : List Tree) : (Tree.node c).code = graftCode c := by
  sorry

theorem decode_profile (t : Tree) : decodeGain t.code = t.gain := by
  sorry

theorem finite_recursion (c : List Tree) :
    ((Tree.node c).gain, (Tree.node c).code) = (decodeGain (graftCode c), graftCode c) := by
  sorry

theorem ceiling_sum (a : ℕ) (ha : 1 ≤ a) :
    ancestors a (depthNeeded a) = depthNeeded a+a-1-popcount (a-1) := by
  sorry

theorem threshold_iff (n s : ℕ) (hs : 1 ≤ s) :
    (∃ t : Tree, t.Binary ∧ t.leaves = n ∧ 2*s ≤ t.gain) ↔ threshold s ≤ n := by
  sorry

theorem attained_binary_max (n : ℕ) (hn : 2 ≤ n) :
    (∃ t : Tree, t.Binary ∧ t.leaves = n ∧ t.gain = binaryMax n) ∧
      ∀ t : Tree, t.Binary → t.leaves = n → t.gain ≤ binaryMax n := by
  sorry

theorem maximizing_prefix (t : Tree) (hbin : t.Binary) (hn : 4 ≤ t.leaves) :
    t.gain = binaryMax t.leaves ↔
      ∃ a d : ℕ, largestS t.leaves ≤ a ∧ depthNeeded a ≤ d ∧
        1+2*a+largestS t.leaves+ancestors a d ≤ t.leaves ∧
        t.forks d = a ∧ t.forks (d+1) = a+largestS t.leaves := by
  sorry

theorem minimum_one (n : ℕ) (hn : 2 ≤ n) :
    (∃ t : Tree, t.Valid ∧ t.leaves = n ∧ t.gain = 1) ∧
      ∀ t : Tree, t.Valid → t.leaves = n → 1 ≤ t.gain := by
  sorry

theorem profile_burnside {h : ℕ} (w : W h) (n : ℕ) (hw : profileOK n w) :
    (orbitCount n w : ℚ) = cycleSum n w := by
  sorry

theorem arbitrary_minimizer_count (n : ℕ) (hn : 2 ≤ n) :
    countByProfiles n (fun _ w => (orbitCount n w : ℚ)) =
      countByProfiles n (fun _ w => cycleSum n w) := by
  sorry
end WidthExtremaChallenge
