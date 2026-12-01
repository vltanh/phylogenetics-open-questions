module
public import Mathlib
public noncomputable section
open scoped BigOperators Classical
namespace BOne

inductive Model | yule | pda deriving DecidableEq
inductive Tree | leaf | fork (left right : Tree) deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def height : Tree → ℕ
  | .leaf => 0
  | .fork a b => max (height a) (height b) + 1

def toll (t : Tree) : ℚ := (height t : ℚ)⁻¹

def full : Tree → ℚ
  | .leaf => 0
  | .fork a b => full a + full b + toll (.fork a b)

def proper (t : Tree) : ℚ := full t - toll t

/-- Ordered shapes indexed by internal-node count. -/
def trees : ℕ → List Tree
  | 0 => [.leaf]
  | m + 1 => (List.finRange (m+1)).flatMap fun k =>
      (trees k.val).flatMap fun a => (trees (m-k.val)).map (Tree.fork a)
termination_by m => m
decreasing_by all_goals have := k.isLt; omega

def mult : Model → ℕ → ℕ → ℕ
  | .pda, _, _ => 1
  | .yule, n, k => Nat.choose (n-2) (k-1)

def weight (M : Model) : Tree → ℕ
  | .leaf => 1
  | .fork a b => mult M (leaves a + leaves b) (leaves a) * weight M a * weight M b

@[ext] structure Moment where
  count : ℚ
  first : ℚ
  second : ℚ
  deriving DecidableEq

def singleton (w x : ℚ) : Moment := ⟨w, w*x, w*x^2⟩
def plus (u v : Moment) : Moment := ⟨u.count+v.count,u.first+v.first,u.second+v.second⟩
def minus (u v : Moment) : Moment := ⟨u.count-v.count,u.first-v.first,u.second-v.second⟩
def scale (w : ℚ) (u : Moment) : Moment := ⟨w*u.count,w*u.first,w*u.second⟩

def join (u v : Moment) : Moment :=
  ⟨u.count*v.count, u.first*v.count + u.count*v.first,
   u.second*v.count + 2*u.first*v.first + u.count*v.second⟩

def move (t : ℚ) (u : Moment) : Moment :=
  ⟨u.count, u.first+t*u.count, u.second+2*t*u.first+t^2*u.count⟩

def total (a : List Moment) : Moment := a.foldr plus ⟨0,0,0⟩

def tally (xs : List (ℚ × ℚ)) : Moment := total (xs.map fun x => singleton x.1 x.2)
def paired (xs ys : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  xs.flatMap fun x => ys.map fun y => (x.1*y.1,x.2+y.2)

def actual (M : Model) (L : ℚ) (score : Tree → ℚ) (n h : ℕ) : Moment :=
  total (((trees (n-1)).filter fun t => decide (height t ≤ h)).map
    fun t => singleton (weight M t) (L * score t))

/-- One height layer of the recurrence. The two components carry F and B1. -/
def row (M : Model) (L : ℚ) : ℕ → ℕ → Moment × Moment
  | 0, n =>
    let a := if n = 1 then singleton 1 0 else singleton 0 0
    (a, a)
  | h+1, n =>
    if n ≤ 1 then row M L h n else
    let r := total ((List.finRange (n-1)).map fun i =>
       let k := i.val+1
       scale (mult M n k) (join (row M L h k).1 (row M L h (n-k)).1))
    let old := row M L h n
    (plus old.1 (move (L / (h+1 : ℕ)) (minus r old.2)), r)

def mass (M : Model) (n : ℕ) : ℚ :=
  ((trees (n-1)).map (fun t => (weight M t : ℚ))).sum

def avg (M : Model) (n : ℕ) (f : Tree → ℚ) : ℚ :=
  ((trees (n-1)).map (fun t => (weight M t : ℚ)*f t)).sum / mass M n

def mean (M : Model) (n : ℕ) : ℚ := avg M n proper
def variance (M : Model) (n : ℕ) : ℚ := avg M n (fun t => (proper t)^2) - (mean M n)^2
def tau (M : Model) (n : ℕ) : ℚ := avg M n toll

def cat (j : ℕ) : ℕ := Nat.choose (2*j) j / (j+1)
def fringeCount : Model → ℕ → ℕ → ℚ
  | .yule, n, k => 2*(n : ℚ)/((k : ℚ)*(k+1))
  | .pda, n, k => (n-k+1 : ℕ)*(cat (n-k) : ℚ)*cat (k-1)/cat (n-1)

def limitMass : Model → ℕ → ℚ
  | .yule, k => 2/((k : ℚ)*(k+1))
  | .pda, k => (cat (k-1) : ℚ)/4^(k-1)

def slope (M : Model) : ℝ :=
  ∑' j : ℕ, ((limitMass M (j+2) * tau M (j+2) : ℚ) : ℝ)

def slopePartial (M : Model) (K : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 2 K, limitMass M k * tau M k

def slopeError (M : Model) (K : ℕ) : ℚ :=
  (1 - ∑ k ∈ Finset.Icc 2 K, limitMass M k) / (Nat.clog 2 (K+1) : ℚ)

def numberOfSplits (N : ℕ) := ∑ n ∈ Finset.Icc 2 N, (n-1)^2

def sixA : Tree :=
  let d := Tree.fork .leaf .leaf
  .fork d (.fork d d)

def sixB : Tree :=
  let a := Tree.fork .leaf (.fork .leaf .leaf)
  .fork a a

def varFloor : Model → ℚ
  | .yule => 1/2940
  | .pda => 1/8192

def markedVariance : Model → ℚ
  | .yule => 1/140
  | .pda => 1/336

def prob (M : Model) (n : ℕ) (P : Tree → Prop) : ℝ := by
  classical
  exact ((avg M n (fun t => if P t then 1 else 0) : ℚ) : ℝ)

def normalCDF (v x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, Real.exp (-(y^2)/(2*v))/Real.sqrt (2*Real.pi*v)

def centeredCDF (M : Model) (n : ℕ) (x : ℝ) : ℝ :=
  prob M n fun t => ((proper t - mean M n : ℚ) : ℝ)/Real.sqrt n ≤ x

def errorProb (M : Model) (n : ℕ) : ℝ :=
  prob M n fun t => match M with
    | .yule => proper t / n ≤ 12/25
    | .pda => 12/25 < proper t / n

end BOne

namespace BOneChallenge
open BOne Filter
open scoped BigOperators Classical

theorem root_omission (a b : Tree) : proper (.fork a b) = full a + full b := by
  sorry

theorem shift_singleton (v w x : ℚ) :
    move v (singleton w x) = singleton w (x+v) := by
  sorry

theorem independent_pair (v w x y : ℚ) :
    join (singleton v x) (singleton w y) = singleton (v*w) (x+y) := by
  sorry

theorem translate_list (t : ℚ) (xs : List (ℚ × ℚ)) :
    tally (xs.map fun x => (x.1,x.2+t)) = move t (tally xs) := by
  sorry

theorem product_lists (xs ys : List (ℚ × ℚ)) :
    tally (paired xs ys) = join (tally xs) (tally ys) := by
  sorry

theorem height_condition (a b : Tree) (h : ℕ) :
    height (.fork a b) ≤ h+1 ↔ height a ≤ h ∧ height b ≤ h := by
  sorry

theorem recurrence_correct (M : Model) (L : ℚ) (n h : ℕ) (hn : 1 ≤ n) :
    row M L h n = (actual M L full n h, actual M L proper n h) := by
  sorry

theorem raw_readout (M : Model) (L : ℚ) (n : ℕ) (hn : 0 < n) (hL : 0 < L) :
    let r := (row M L (n-1) n).2
    mean M n = r.first/(L*r.count) ∧
    variance M n = r.second/(L^2*r.count) - (r.first/(L*r.count))^2 := by
  sorry

theorem cubic_visits (N : ℕ) : numberOfSplits N ≤ N^3 := by
  sorry

theorem six_moments :
    (mean .yule 6, variance .yule 6) = (257/90,2257/16200) ∧
    (mean .pda 6, variance .pda 6) = (109/42,80/441) := by
  sorry

theorem fringe_mean (M : Model) (n : ℕ) (hn : 0 < n) :
    mean M n = ∑ k ∈ Finset.Ico 2 n, fringeCount M n k * tau M k := by
  sorry

theorem limiting_mean (M : Model) :
    Tendsto (fun n : ℕ => (mean M n : ℝ)/n) atTop (nhds (slope M)) := by
  sorry

theorem certified_tail (M : Model) (K : ℕ) (hK : 2 ≤ K) :
    0 ≤ slope M - (slopePartial M K : ℝ) ∧
      slope M - (slopePartial M K : ℝ) ≤ (slopeError M K : ℝ) := by
  sorry

theorem separated_means :
    5318/10000 < slope .yule ∧ slope .yule < 5385/10000 ∧
    4040/10000 < slope .pda ∧ slope .pda < 4307/10000 := by
  sorry

theorem yule_mean_error (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (n : ℝ)*slope .yule - mean .yule n ∧
    (n : ℝ)*slope .yule - mean .yule n ≤ 2/(Nat.clog 2 n : ℝ) := by
  sorry

theorem equal_height_witness :
    height sixA = 3 ∧ height sixB = 3 ∧ full sixA = 23/6 ∧
    full sixB = 10/3 ∧ weight .yule sixA = 8 ∧ weight .yule sixB = 6 ∧
    weight .pda sixA = 1 ∧ weight .pda sixB = 1 := by
  sorry

theorem position_constants :
    ((8/120 : ℚ)*(6/120))/(4*(8/120+6/120)) = markedVariance .yule ∧
    ((1/42 : ℚ)*(1/42))/(4*(1/42+1/42)) = markedVariance .pda ∧
    limitMass .yule 6 * markedVariance .yule = varFloor .yule ∧
    limitMass .pda 6 * markedVariance .pda = varFloor .pda := by
  sorry

theorem conditional_variance_bound (M : Model) (n : ℕ) (hn : 6 < n) :
    fringeCount M n 6 * markedVariance M ≤ variance M n := by
  sorry

theorem width_toll_bound (m h w : ℝ) (hm : 0 < m) (hh : 1 ≤ h)
    (hw : 0 ≤ w) (levels : m ≤ (h+1)*w) : h⁻¹ ^ 2 ≤ 4*w^2/m^2 := by
  sorry

theorem variance_and_gaussian (M : Model) :
    ∃ v : ℝ, (varFloor M : ℝ) ≤ v ∧
      Tendsto (fun n : ℕ => (variance M n : ℝ)/n) atTop (nhds v) ∧
      ∀ x : ℝ, Tendsto (fun n => centeredCDF M n x) atTop (nhds (normalCDF v x)) := by
  sorry

theorem classifier_error (M : Model) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, errorProb M n ≤ C/n := by
  sorry
end BOneChallenge
