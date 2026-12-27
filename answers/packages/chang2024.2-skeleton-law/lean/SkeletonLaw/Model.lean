module
public import SkeletonLaw.Defs
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

structure Profile where
  rows : Finset ℕ
  p : ℕ → ℝ
  blocks : ℕ → Finset ℕ
  outcomes : ℕ → ℕ → Finset ℕ
  prob : ℕ → ℕ → ℕ → ℝ
  active : ℕ → ℕ → ℕ → ℕ
  rate : ℕ → ℕ → ℕ → ℝ
  pos : ∀ i ∈ rows, 0 ≤ p i
  norm : ∑ i ∈ rows, p i = 1
  nonneg : ∀ i ∈ rows, ∀ j ∈ blocks i, ∀ o ∈ outcomes i j, 0 ≤ prob i j o
  total : ∀ i ∈ rows, ∀ j ∈ blocks i, ∑ o ∈ outcomes i j, prob i j o = 1
  unit : ∀ i ∈ rows, ∀ j ∈ blocks i, ∀ o ∈ outcomes i j,
    0 ≤ rate i j o ∧ rate i j o ≤ 1
  empty : ∀ i ∈ rows, ∀ j ∈ blocks i, ∀ o ∈ outcomes i j,
    active i j o = 0 → rate i j o = 1

def factor (P : Profile) (v : ℝ) (i j : ℕ) :=
  mass (P.outcomes i j) (P.prob i j) (eventWeight v (P.active i j) (P.rate i j))

def risk (P : Profile) (i j : ℕ) :=
  mass (P.outcomes i j) (P.prob i j) (fun o => if P.active i j o = 0 then 0 else 1)

def partition (P : Profile) (v : ℝ) :=
  mass P.rows P.p (fun i => ∏ j ∈ P.blocks i, factor P v i j)

structure Window where
  keep : Finset ℕ
  useBlocks : ℕ → Finset ℕ
  b : ℕ → ℕ → ℝ
  e : ℕ → ℕ → ℝ

structure Estimates (P : Profile) (W : Window) (v L ε : ℝ) : Prop where
  sub : ∀ i ∈ P.rows, W.useBlocks i ⊆ P.blocks i
  outside : mass P.rows P.p (fun i => ∑ j ∈ P.blocks i \ W.useBlocks i, risk P i j) ≤ ε
  bad : ∑ i ∈ P.rows, P.p i * (1 - hit W.keep i) ≤ ε
  pos : ∀ i ∈ P.rows, i ∈ W.keep → ∀ j ∈ W.useBlocks i, 0 ≤ W.b i j
  localError : ∀ i ∈ P.rows, i ∈ W.keep → ∀ j ∈ W.useBlocks i,
    |factor P v i j - (1 - W.b i j)| ≤ W.e i j
  small : ∀ i ∈ P.rows, i ∈ W.keep → (∑ j ∈ W.useBlocks i, (W.e i j + W.b i j^2)) ≤ ε
  intensity : ∀ i ∈ P.rows, i ∈ W.keep → |(∑ j ∈ W.useBlocks i, W.b i j) - L| ≤ ε

def normalized (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (n d : ℕ) :=
  V n d / refs n a

def bridge (P : ℕ → Profile) (V : ℕ → ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n ≥ 2, ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    series (normalized V a n) (n-1) v = partition (P n) v

def controls (P : ℕ → Profile) (W : ℝ → ℝ → ℕ → Window) (A B : ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, Estimates (P n) (W v ε n) v (penalty v A B) ε

def target (A B : ℝ) (k : ℕ) := exp (-A) * B^k / k.factorial

end SkeletonLaw
