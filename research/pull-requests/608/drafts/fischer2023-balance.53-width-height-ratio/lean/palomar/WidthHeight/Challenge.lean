module
public import Mathlib

public noncomputable section
namespace WidthHeight
open scoped BigOperators
open MeasureTheory

inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .fork l r => 1 + max l.height r.height

def Tree.level : Tree → ℕ → ℕ
  | _, 0 => 1
  | .leaf, _+1 => 0
  | .fork l r, d+1 => l.level d + r.level d

def Tree.width (t : Tree) : ℕ :=
  (Finset.range (t.height+1)).sup t.level

def Tree.ratio (t : Tree) : ℝ := (t.width : ℝ) / t.height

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
def mean (M : Model) (n : ℕ) : ℝ := average M n Tree.ratio
def varR (M : Model) (n : ℕ) : ℝ :=
  average M n (fun t => (t.ratio-mean M n)^2)

def capHist (M : Model) (n c h : ℕ) : ℕ :=
  ∑ t ∈ allTrees n, if t.width ≤ 2*c ∧ t.height = h then t.weight M else 0

/-- B_c(s,k;x) at height coefficient h. The height decreases at every step. -/
def slots (c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => if k = 0 then 1 else 0
  | h+1, s, k => ∑ i ∈ Finset.Icc 1 (min s (min k c)),
      s.choose i * slots c h (2*i) (k-i)

/-- Every new parent level uses one transition for the level, then one per split.
Initial fuel 3*n+2 also covers the terminal empty frontier. -/
def frontier (M : Model) (c : ℕ) : ℕ → Bool → List ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, true, pending, _, h =>
    if pending.isEmpty then (if h = 0 then 1 else 0) else
    if c < pending.length ∨ h = 0 then 0
    else frontier M c fuel false pending [] (h-1)
  | fuel+1, false, [], emitted, h => frontier M c fuel true emitted [] h
  | fuel+1, false, s::pending, emitted, h =>
    if c < emitted.length then 0 else
    ∑ i ∈ Finset.Icc 1 (s-1), branchWeight M s i *
      frontier M c fuel false pending
        ((((i :: (s-i) :: emitted).filter (fun v => 1 < v)).mergeSort (· ≤ ·))) h

def raw (M : Model) (n k : ℕ) : ℝ :=
  (∑ c ∈ Finset.Icc 1 (n/2), ∑ h ∈ Finset.Icc 1 (n-1),
    ((capHist M n c h : ℝ) - capHist M n (c-1) h) * ((2*c : ℝ) / h)^k) / total M n

/-- Three independent standard Brownian bridges, via their joint characteristic
function at finite families of times. Their Euclidean norm is the normalized excursion. -/
def StandardBridges {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Fin 3 → ℝ → Ω → ℝ) : Prop :=
  (∀ j t, Measurable (B j t)) ∧
  (∀ᵐ ω ∂P, ∀ j, ContinuousOn (fun t => B j t ω) (Set.Icc 0 1)) ∧
  ∀ (m : ℕ) (coord : Fin m → Fin 3) (t a : Fin m → ℝ), (∀ i, t i ∈ Set.Icc 0 1) →
    let X := fun ω => ∑ i, a i * B (coord i) (t i) ω
    let V := ∑ i, ∑ j, if coord i = coord j then
      a i * a j * (min (t i) (t j) - t i * t j) else 0
    (∫ ω, Real.cos (X ω) ∂P) = Real.exp (-V/2) ∧ (∫ ω, Real.sin (X ω) ∂P) = 0

def exc {Ω : Type*} (B : Fin 3 → ℝ → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  Real.sqrt (∑ j, (B j t ω)^2)

def limitRatio {Ω : Type*} (B : Fin 3 → ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((exc B ω) '' (Set.Icc 0 1)) / (∫ t in (0:ℝ)..1, (exc B ω t)⁻¹)

def frontierStates (n : ℕ) : Set (List ℕ × List ℕ) :=
  {p | p.1.Pairwise (· ≤ ·) ∧ p.2.Pairwise (· ≤ ·) ∧
    (∀ v ∈ p.1 ++ p.2, 2 ≤ v) ∧ p.1.sum + p.2.sum ≤ n}

end WidthHeight

namespace WidthHeightChallenge
open WidthHeight Filter Topology
open scoped BigOperators

theorem model_counts (n : ℕ) (hn : 2 ≤ n) :
    total .yule n = (n-1).factorial ∧ total .uniform n * n = (2*n-2).choose (n-1) := by
  sorry

theorem uniform_transfer (n c h : ℕ) (hn : 2 ≤ n) :
    slots c h 1 (n-1) = capHist .uniform n c h := by
  sorry

theorem split_transfer (M : Model) (n c h : ℕ) (hn : 2 ≤ n) :
    frontier M c (3*n+2) true [n] [] h = capHist M n c h := by
  sorry

theorem moment_formula (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ varR M n = raw M n 2 - (raw M n 1)^2 := by
  sorry

theorem four_leaves :
    mean .uniform 4 = 14/15 ∧ varR .uniform 4 = 64/225 ∧
    mean .yule 4 = 10/9 ∧ varR .yule 4 = 32/81 := by
  sorry

theorem deterministic_bound (t : Tree) (ht : 2 ≤ t.size) :
    t.ratio ≤ 2*(t.width : ℝ)^2 / (2*(t.size : ℝ)-1) := by
  sorry

theorem frontier_state_bound :
    ∃ C > (0 : ℝ), ∀ n : ℕ, (frontierStates n).Finite ∧
      ((frontierStates n).ncard : ℝ) ≤ Real.exp (C * Real.sqrt n) := by
  sorry

theorem uniform_ratio_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin 3 → ℝ → Ω → ℝ)
    (hB : StandardBridges P B) (x : ℝ)
    (hx : P {ω | limitRatio B ω = x} = 0) :
    Tendsto (fun n => average .uniform n (fun t => if t.ratio ≤ x then 1 else 0))
      atTop (𝓝 ((P {ω | limitRatio B ω ≤ x}).toReal)) := by
  sorry

theorem uniform_moment_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin 3 → ℝ → Ω → ℝ)
    (hB : StandardBridges P B) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n => average .uniform n (fun t => t.ratio ^ p)) atTop
      (𝓝 (∫ ω, (limitRatio B ω) ^ p ∂P)) := by
  sorry

theorem uniform_limits {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin 3 → ℝ → Ω → ℝ)
    (hB : StandardBridges P B) :
    let a := ∫ ω, limitRatio B ω ∂P
    let b := ∫ ω, (limitRatio B ω - a)^2 ∂P
    1/2 < a ∧ 0 < b ∧ Tendsto (varR .uniform) atTop (𝓝 b) := by
  sorry

theorem yule_mean (c : ℝ) (hc : 2 < c) (hroot : c * Real.log (2 * Real.exp 1 / c) = 1) :
    let β := 3 / (2 * Real.log (c/2))
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      |mean .yule n * c * Real.sqrt Real.pi * L ^ (3/2 : ℝ) / n -
        1 - β * Real.log L / (c*L)| ≤ K/L := by
  sorry

theorem yule_variance :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop, varR .yule n ≤ K * (n : ℝ)^2 / (Real.log n)^5 := by
  sorry
end WidthHeightChallenge
