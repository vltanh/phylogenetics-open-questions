module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.List
@[expose] public noncomputable section
namespace BNNICertificates

abbrev Side := Finset ℕ
abbrev Topology := Finset Side
abbrev Matrix := ℕ → ℕ → ℝ

def «universe» (n : ℕ) : Side := Finset.range n

/-- Orient each internal split away from taxon 0. -/
def binary (n : ℕ) (T : Topology) : Prop :=
  3 ≤ n ∧ T.card = n - 3 ∧
  (∀ s ∈ T, s ⊆ «universe» n ∧ 0 ∉ s ∧ 2 ≤ s.card ∧ s.card ≤ n - 2) ∧
  ∀ s ∈ T, ∀ t ∈ T, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def neighbor (n : ℕ) (W V : Topology) : Prop :=
  binary n W ∧ binary n V ∧ (W \ V).card = 1 ∧ (V \ W).card = 1

def cut (s : Side) (i j : ℕ) : ℝ :=
  if (i ∈ s ↔ j ∈ s) then 0 else 1

noncomputable def weight (W : Topology) (i j : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (1 + (W.filter (fun s => ¬ (i ∈ s ↔ j ∈ s))).card)

noncomputable def score (n : ℕ) (W : Topology) (D : Matrix) : ℝ :=
  ∑ i ∈ «universe» n, ∑ j ∈ («universe» n).filter (fun j => i < j),
    weight W i j * D i j

noncomputable def gain (n : ℕ) (W V : Topology) (D : Matrix) : ℝ :=
  score n W D - score n V D

noncomputable def trueDistance (T : Topology) (length : Side → ℝ)
    (pendant : ℕ → ℝ) : Matrix := fun i j =>
  if i = j then 0 else pendant i + pendant j + ∑ s ∈ T, length s * cut s i j

/-- Only the upper triangle is observed by the score. -/
def close (n : ℕ) (D D' : Matrix) (δ : ℝ) : Prop :=
  ∀ i ∈ «universe» n, ∀ j ∈ «universe» n, i < j → |D i j - D' i j| ≤ δ

def clusters (n : ℕ) (T W : Topology) : Topology :=
  let rest := («universe» n).erase 0
  insert rest ((T ∩ W) ∪ rest.image (fun i => ({i} : Side)))

noncomputable def children (C : Topology) (s : Side) : Topology := by
  classical
  exact C.filter (fun t => t ⊂ s ∧ ¬ ∃ u ∈ C, t ⊂ u ∧ u ⊂ s)

def widthAtMost (d n : ℕ) (T W : Topology) : Prop :=
  let C := clusters n T W
  ∀ s ∈ C, 2 ≤ s.card → 1 + (children C s).card ≤ d

def certificate (n : ℕ) (T W : Topology) (moves : List Topology) (margin : ℝ) : Prop :=
  moves ≠ [] ∧ (∀ V ∈ moves, neighbor n W V) ∧
  (∀ s ∈ T, 0 ≤ (moves.map (fun V => gain n W V (cut s))).sum) ∧
  margin * moves.length ≤ ∑ s ∈ T, (moves.map (fun V => gain n W V (cut s))).sum

def step (n : ℕ) (D : Matrix) (W V : Topology) : Prop :=
  neighbor n W V ∧ score n V D < score n W D

def terminal (n : ℕ) (D : Matrix) (W : Topology) : Prop :=
  ∀ V, ¬ step n D W V

open scoped Classical

def scaled (n : ℕ) (W : Topology) (s : Side) : ℤ :=
  ∑ i ∈ «universe» n, ∑ j ∈ («universe» n).filter (fun j => i < j),
    if i ∈ s ↔ j ∈ s then 0 else
      (2 : ℤ) ^ (n - (1 + (W.filter (fun t => ¬ (i ∈ t ↔ j ∈ t))).card))

def rawGain (n : ℕ) (W V : Topology) (s : Side) := scaled n W s - scaled n V s

def sumGain (n : ℕ) (W : Topology) (l : List Topology) (s : Side) :=
  (l.map (fun V => rawGain n W V s)).sum

def verifiedRow (n : ℕ) (T W : Topology) (l : List Topology) : Prop :=
  l ≠ [] ∧ (∀ V ∈ l, neighbor n W V) ∧
  (∀ s ∈ T, 0 ≤ sumGain n W l s) ∧
  (2:ℤ)^n * l.length ≤ 6 * ∑ s ∈ T, sumGain n W l s

def Table (d : ℕ) : Prop :=
  ∀ n ≤ d, ∀ T W, binary n T → binary n W → W ≠ T → Disjoint W T →
    ∃ l : List Topology, l.length ≤ 6 ∧ verifiedRow n T W l

def Admits (n : ℕ) (s : Side) : Prop :=
  s ⊆ «universe» n ∧ 0 ∉ s ∧ 2 ≤ s.card ∧ s.card ≤ n - 2

structure Ports (n k : ℕ) where
  block : ℕ → Side
  many : 3 ≤ k
  live : ∀ i ∈ «universe» k, (block i).Nonempty
  separate : ∀ i ∈ «universe» k, ∀ j ∈ «universe» k, i ≠ j → Disjoint (block i) (block j)
  union : («universe» k).biUnion block = «universe» n
  root : 0 ∈ block 0

namespace Ports
variable {n k : ℕ} (P : Ports n k)

def expand (s : Side) := s.biUnion P.block

def view (F : Topology) : Topology :=
  («universe» k).powerset.filter fun t => Admits k t ∧ P.expand t ∈ F

def side (i : ℕ) (t : Side) := if t ⊆ P.block i then t else «universe» n \ t
def Fr (i : ℕ) (t : Side) := P.side i t ⊆ P.block i
def fringe (F : Topology) (i : ℕ) := F.filter (P.Fr i)
def dirs (F : Topology) (i : ℕ) := (P.fringe F i).image (P.side i)
def inner (F : Topology) := (P.view F).image P.expand
def fringeAll (F : Topology) := («universe» k).biUnion (P.fringe F)
def Refines (F : Topology) := ∀ t ∈ F, t ∈ P.inner F ∨ t ∈ P.fringeAll F

def fill (F H : Topology) := H.image P.expand ∪ P.fringeAll F

end Ports

end BNNICertificates
