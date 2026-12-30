module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open scoped BigOperators

namespace CoupledQuartets

abbrev Label := Fin 4
abbrev Slot := Fin 2
abbrev Resolution := Fin 3
abbrev QuartetState (v : ℕ) := Label → Fin v
abbrev Pair := {ij : Label × Label // ij.1 < ij.2}

structure Network (v : ℕ) where
  parent : Fin v → Slot → Fin v
  survival : Fin v → Slot → ℝ
  inheritance : Fin v → Slot → ℝ
  parent_lt : ∀ x, x.val ≠ 0 → ∀ j, parent x j < x

def valid {v : ℕ} (N : Network v) : Prop :=
  (∀ x j, 0 ≤ N.survival x j ∧ N.survival x j ≤ 1) ∧
  (∀ x j, 0 ≤ N.inheritance x j) ∧
  ∀ x, ∑ j, N.inheritance x j = 1

def resolution (ij : Pair) : Resolution :=
  if (ij.val.1.val = 0 ∧ ij.val.2.val = 1) ∨
      (ij.val.1.val = 2 ∧ ij.val.2.val = 3) then 0
  else if (ij.val.1.val = 0 ∧ ij.val.2.val = 2) ∨
      (ij.val.1.val = 1 ∧ ij.val.2.val = 3) then 1
  else 2

def latest {v : ℕ} (s : QuartetState v) : Fin v :=
  max (max (s 0) (s 1)) (max (s 2) (s 3))

def advance {v : ℕ} (N : Network v) (s : QuartetState v)
    (a : Label → Slot) : QuartetState v :=
  fun i => if s i = latest s then N.parent (latest s) (a i) else s i

def active {v : ℕ} (s : QuartetState v) (a : Label → Slot) (j : Slot) : Finset Label :=
  Finset.univ.filter (fun i => s i = latest s ∧ a i = j)

noncomputable def allocationMass {v : ℕ} (N : Network v) (common : Bool)
    (s : QuartetState v) (a : Label → Slot) : ℝ := by
  classical
  exact if ∀ i, s i ≠ latest s → a i = 0 then
    if common then
      ∑ j : Slot, if ∀ i, s i = latest s → a i = j
        then N.inheritance (latest s) j else 0
    else
      ∏ i : Label, if s i = latest s then N.inheritance (latest s) (a i) else 1
  else 0

noncomputable def pairCount {v : ℕ} (s : QuartetState v) (a : Label → Slot)
    (j : Slot) : ℕ :=
  (active s a j).card.choose 2

noncomputable def keep {v : ℕ} (N : Network v) (s : QuartetState v)
    (a : Label → Slot) (j : Slot) : ℝ :=
  N.survival (latest s) j ^ pairCount s a j

noncomputable def hit {v : ℕ} (N : Network v) (s : QuartetState v)
    (a : Label → Slot) (j : Slot) (i : Resolution) : ℝ := by
  classical
  exact if pairCount s a j = 0 then 0 else
    (1 - keep N s a j) / (pairCount s a j : ℝ) *
      ((Finset.univ.filter fun p : Pair =>
        p.val.1 ∈ active s a j ∧ p.val.2 ∈ active s a j ∧ resolution p = i).card : ℝ)

noncomputable def value {v : ℕ} (N : Network v) (common : Bool) :
    ℕ → QuartetState v → Resolution → ℝ
  | 0, _, _ => 1/3
  | k + 1, s, i =>
      if (latest s).val = 0 then 1/3 else
      ∑ a : Label → Slot, allocationMass N common s a *
        (hit N s a 0 i + keep N s a 0 * hit N s a 1 i +
          keep N s a 0 * keep N s a 1 * value N common k (advance N s a) i)

noncomputable def cf {v : ℕ} (N : Network v) (common : Bool)
    (s : QuartetState v) (i : Resolution) : ℝ :=
  value N common (4 * v) s i

abbrev Parameter (v : ℕ) := (Fin v × Slot) ⊕ (Fin v × Slot)

def parameters {v : ℕ} (N : Network v) : Parameter v → ℝ
  | .inl (x, j) => N.survival x j
  | .inr (x, j) => N.inheritance x j

def switchStep {v : ℕ} (N : Network v) (a : Fin v → Slot) (x : Fin v) : Fin v :=
  if x.val = 0 then x else N.parent x (a x)

def switchAncestors {v : ℕ} (N : Network v) (a : Fin v → Slot)
    (x : Fin v) : Finset (Fin v) :=
  (Finset.range (v + 1)).image (fun k => (switchStep N a)^[k] x)

def pairAncestorRank {v : ℕ} (N : Network v) (a : Fin v → Slot)
    (s : QuartetState v) (p : Pair) : ℕ :=
  ((switchAncestors N a (s p.val.1)) ∩ (switchAncestors N a (s p.val.2))).sup Fin.val

noncomputable def switchSplit {v : ℕ} (N : Network v) (a : Fin v → Slot)
    (s : QuartetState v) : Resolution := by
  classical
  let k := Finset.univ.sup (pairAncestorRank N a s)
  exact if ∃ p : Pair, pairAncestorRank N a s p = k ∧ resolution p = 0 then 0
    else if ∃ p : Pair, pairAncestorRank N a s p = k ∧ resolution p = 1 then 1 else 2

noncomputable def switchLaw {v : ℕ} (N : Network v)
    (s : QuartetState v) (i : Resolution) : ℝ :=
  ∑ a : Fin v → Slot, if switchSplit N a s = i
    then ∏ x, N.inheritance x (a x) else 0

noncomputable def possibleChildren {v : ℕ} (N : Network v) (x : Fin v) :
    Finset (Fin v × Slot) := by
  classical
  exact Finset.univ.filter (fun ij =>
    ij.1.val ≠ 0 ∧ 0 < N.inheritance ij.1 ij.2 ∧ N.parent ij.1 ij.2 = x)

abbrev CFTable (q : ℕ) := Fin q → Resolution → ℝ
abbrev Counts (q : ℕ) := Fin q → Resolution → ℕ

def isCF {q : ℕ} (p : CFTable q) : Prop :=
  (∀ k i, 0 ≤ p k i) ∧ ∀ k, ∑ i, p k i = 1

noncomputable def score {q : ℕ} (c : Counts q) (p : CFTable q) : ℝ :=
  ∏ k, ∏ i, p k i ^ c k i

def equalTotal {q : ℕ} (c : Counts q) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ k, ∑ i, c k i = n

noncomputable def profile {q : ℕ} (I : Set (CFTable q)) (c : Counts q) : ℝ :=
  sSup (score c '' I)

end CoupledQuartets
