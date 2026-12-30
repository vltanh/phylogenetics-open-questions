module
public import Mathlib

@[expose] public noncomputable section

namespace CPMoments
section
open scoped BigOperators
inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def branchWeight (M : Model) (s i : ℕ) : ℕ :=
  match M with
  | .uniform => 1
  | .yule => Nat.choose (s-2) (i-1)

def Tree.weight (M : Model) : Tree → ℕ
  | .leaf => 1
  | .fork l r => branchWeight M (l.size+r.size) l.size * l.weight M * r.weight M

def total (M : Model) (n : ℕ) : ℕ := ∑ t ∈ allTrees n, t.weight M
def average (M : Model) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  (∑ t ∈ allTrees n, (t.weight M : ℝ) * f t) / total M n
def h (x : ℕ) := 1+x.choose 2
def combine (x y : ℕ) := h (max x y)+min x y
def Tree.rank : Tree → ℕ
  | .leaf => 1
  | .fork l r => combine l.rank r.rank
def support (s : ℕ) := (allTrees s).image Tree.rank
def cuts (d : ℕ) := (Finset.Icc 1 d).biUnion support
abbrev Moments := ℕ → ℝ
def on (M : Model) (s : ℕ) (B : ℕ → Prop) (f : ℕ → ℕ) (j : ℕ) : ℝ := by
  classical
  exact ∑ t ∈ allTrees s, if B t.rank then (t.weight M : ℝ)*(f t.rank : ℝ)^j else 0
def raw (M : Model) (s j : ℕ) := average M s (fun t => (t.rank : ℝ)^j)
def variance (M : Model) (s : ℕ) := raw M s 2 - (raw M s 1)^2
def prob (M : Model) (s x : ℕ) := average M s (fun t => if t.rank=x then 1 else 0)
def power (x j : ℕ) : ℝ := (x : ℝ)^j
def star (u v : Moments) (j : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (j+1), (j.choose d : ℝ)*u d*v (j-d)
def joint (M : Model) (i j : ℕ) (cond : ℕ → ℕ → Prop) (k : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ allTrees i, ∑ b ∈ allTrees j, if cond a.rank b.rank then
    (a.weight M : ℝ)*b.weight M*(combine a.rank b.rank : ℝ)^k else 0
def boundary (M : Model) (i j x b k : ℕ) : ℝ :=
  let p := on M i (·=x) id 0
  let q := on M j (·=x) id 0
  star (power (h x)) (fun d => p*on M j (·≤b) id d + q*on M i (·≤b) id d) k -
   (if b=x then p*q*power (h x+x) k else 0)
def g (x : ℕ) := h x+1
def catRank (n : ℕ) := g^[n-5] 12
def pseudoRank (n : ℕ) := g^[n-5] 8
def thirdRank (n : ℕ) := g^[n-5] 6
def pcat (M : Model) (n : ℕ) := prob M n (catRank n)
def ppseudo (M : Model) (n : ℕ) := prob M n (pseudoRank n)
def remainder (M : Model) (n j : ℕ) : ℝ :=
  raw M n j-pcat M n*(catRank n : ℝ)^j-ppseudo M n*(pseudoRank n : ℝ)^j
end

section
open scoped BigOperators

theorem h_succ (x : ℕ) : h (x+1) = h x + x := by
  sorry

theorem h_monotone : Monotone h := by
  sorry

theorem h_strict {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : h x < h y := by
  sorry

theorem size_positive (t : Tree) : 1 ≤ t.size := by
  sorry

theorem rank_positive (t : Tree) : 1 ≤ t.rank := by
  sorry

theorem combine_parent_cut {a c x b : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : b ≤ x) :
    combine a c ≤ h x+b ↔ max a c < x ∨ (max a c = x ∧ min a c ≤ b) := by
  sorry

theorem size_of_mem {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  sorry

theorem mem_at_size (t : Tree) : t ∈ allTrees t.size := by
  sorry

theorem sum_forks (n : ℕ) (f : Tree → ℝ) :
    (∑ t ∈ allTrees (n+2), f t) =
      ∑ i : Fin (n+1), ∑ a ∈ allTrees (i.val+1), ∑ b ∈ allTrees (n+1-i.val), f (.fork a b) := by
  sorry
end

section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem star_on (M : Model) (i j : ℕ) (P Q : ℕ → Prop) (f g : ℕ → ℕ) (k : ℕ) :
    star (on M i P f) (on M j Q g) k =
      ∑ a ∈ (allTrees i).filter (fun t => P t.rank),
        ∑ b ∈ (allTrees j).filter (fun t => Q t.rank),
          (a.weight M : ℝ) * b.weight M * ((f a.rank : ℝ) + g b.rank)^k := by
  sorry

theorem star_on_as_pairs (M : Model) (i j : ℕ) (P Q : ℕ → Prop) (f g : ℕ → ℕ)
    (k : ℕ) :
    star (on M i P f) (on M j Q g) k =
      ∑ a ∈ allTrees i, ∑ b ∈ allTrees j,
        if P a.rank ∧ Q b.rank then
          (a.weight M : ℝ) * b.weight M * ((f a.rank : ℝ) + g b.rank)^k
        else 0 := by
  sorry

theorem rank_mem_cuts {D n : ℕ} (hn : 1 ≤ n) (hD : n ≤ D)
    {t : Tree} (ht : t ∈ allTrees n) : t.rank ∈ cuts D := by
  sorry

theorem openGap (M : Model) (D i j lo hi k : ℕ) (hi0 : 1 ≤ i) (hj0 : 1 ≤ j)
    (hsmall : min i j ≤ D) (hgap : ∀ a ∈ cuts D, ¬ (lo < a ∧ a < hi)) :
    joint M i j (fun a b => lo < max a b ∧ max a b < hi) k =
      star (on M i (fun r => lo < r ∧ r < hi) h) (on M j (· ≤ lo) id) k +
      star (on M j (fun r => lo < r ∧ r < hi) h) (on M i (· ≤ lo) id) k := by
  sorry

theorem star_scale_add (u v w : Moments) (p q : ℝ) (k : ℕ) :
    star u (fun d => p*v d+q*w d) k = p*star u v k + q*star u w k := by
  sorry

theorem star_fixed (M : Model) (n c k : ℕ) (P : ℕ → Prop) :
    star (power c) (on M n P id) k =
      ∑ t ∈ allTrees n, if P t.rank then (t.weight M : ℝ) * ((c : ℝ) + t.rank)^k else 0 := by
  sorry

theorem pointBoundary (M : Model) (i j x b k : ℕ) (hb : b ≤ x) :
    joint M i j (fun a c => max a c=x ∧ min a c≤b) k = boundary M i j x b k := by
  sorry

theorem finiteMoments (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    raw M n 1 = on M n (fun _ => True) id 1 / total M n ∧
      variance M n = on M n (fun _ => True) id 2 / total M n -
        (on M n (fun _ => True) id 1 / total M n)^2 := by
  sorry

theorem parentCut (M : Model) (n x b k : ℕ) (hn : 2 ≤ n) (hx : 1 ≤ b ∧ b ≤ x) :
    on M n (· ≤ h x + b) id k =
      ∑ i ∈ Finset.Ico 1 n, (branchWeight M n i : ℝ) *
        (joint M i (n-i) (fun a c => max a c < x) k + boundary M i (n-i) x b k) := by
  sorry
end

section
def Tree.height : Tree → ℕ
  | .leaf => 0
  | .fork l r => max l.height r.height + 1

def catHeight (j : ℕ) : ℕ := g^[j] 1

theorem catHeight_succ (j : ℕ) : catHeight (j+1) = g (catHeight j) := by
  sorry

theorem g_monotone : Monotone g := by
  sorry

theorem catHeight_pos (j : ℕ) : 1 ≤ catHeight j := by
  sorry

theorem catHeight_mono : Monotone catHeight := by
  sorry

theorem rank_height_interval (t : Tree) :
    catHeight t.height ≤ t.rank ∧ t.rank < catHeight (t.height+1) := by
  sorry

def graftOne (t : Tree) : Tree := .fork t .leaf

theorem graftOne_rank (t : Tree) : (graftOne t).rank = g t.rank := by
  sorry

theorem iterated_graft_size_rank (t : Tree) (j : ℕ) :
    (graftOne^[j] t).size = t.size+j ∧ (graftOne^[j] t).rank = g^[j] t.rank := by
  sorry

def cherry : Tree := .fork .leaf .leaf

def leadingSeeds : Tree × Tree × Tree :=
  (graftOne (graftOne (graftOne cherry)), graftOne (.fork cherry cherry),
    .fork (graftOne cherry) cherry)

theorem leading_seeds :
    leadingSeeds.1.size = 5 ∧ leadingSeeds.2.1.size = 5 ∧ leadingSeeds.2.2.size = 5 ∧
    leadingSeeds.1.rank = 12 ∧ leadingSeeds.2.1.rank = 8 ∧ leadingSeeds.2.2.rank = 6 := by
  sorry

theorem leading_ranks_attained (n : ℕ) (hn : 5 ≤ n) :
    catRank n ∈ support n ∧ pseudoRank n ∈ support n ∧ thirdRank n ∈ support n := by
  sorry

theorem leading_ranks_strict (n : ℕ) :
    thirdRank n < pseudoRank n ∧ pseudoRank n < catRank n := by
  sorry
end

section
open scoped BigOperators

theorem raw_two_atoms (M : Model) (n j a b : ℕ) (hab : a ≠ b) :
    raw M n j =
      prob M n a * (a : ℝ)^j + prob M n b * (b : ℝ)^j +
        on M n (fun r => r ≠ a ∧ r ≠ b) id j / total M n := by
  sorry

theorem finiteRemainder_of_rank_cut (M : Model) (n j : ℕ)
    (horder : pseudoRank n < catRank n)
    (hcut : ∀ r ∈ support n, r ≤ thirdRank n ∨ r = pseudoRank n ∨ r = catRank n) :
    0 ≤ remainder M n j ∧ remainder M n j ≤ (thirdRank n : ℝ)^j := by
  sorry

theorem variance_residual_identity (M : Model) (n : ℕ) :
    variance M n - pcat M n*(1-pcat M n)*(catRank n : ℝ)^2 =
      -2*pcat M n*ppseudo M n*catRank n*pseudoRank n +
      ppseudo M n*(1-ppseudo M n)*(pseudoRank n : ℝ)^2 + remainder M n 2 -
      2*(pcat M n*catRank n + ppseudo M n*pseudoRank n)*remainder M n 1 -
      (remainder M n 1)^2 := by
  sorry
end

end CPMoments
