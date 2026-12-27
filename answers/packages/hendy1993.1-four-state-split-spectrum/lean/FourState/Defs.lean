module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace FourState

open scoped BigOperators

/-- Two binary coordinates name the four states, with addition modulo two. -/
abbrev State := Fin 2 × Fin 2

/-- The character table of the four-state substitution group. -/
def sign (a b : State) : ℝ :=
  if a.1 * b.1 + a.2 * b.2 = 0 then 1 else -1

variable {I E : Type*} [Fintype I] [Fintype E]

/-- The joint character evaluated on a labelled site pattern. -/
def kernel (u x : I → State) : ℝ := ∏ i, sign (u i) (x i)

/-- Finite Fourier transform, with unnormalized forward convention. -/
noncomputable def spectrum [DecidableEq I] (p : (I → State) → ℝ) (u : I → State) : ℝ :=
  ∑ x, p x * kernel u x

/-- Sites relative to a distinguished leaf, with each side oriented away from it. -/
def pattern [DecidableEq I] (side : E → Finset I) (z : E → State) (i : I) : State :=
  ∑ e, if i ∈ side e then z e else 0

/-- Convert the edge sets of the reference-to-taxon paths into oriented split sides. -/
def sidesOfPaths [DecidableEq E] (paths : I → Finset E) (e : E) : Finset I :=
  Finset.univ.filter fun i => e ∈ paths i

/-- Sum of frequency indices on the specified side of an edge. -/
def cut (side : E → Finset I) (u : I → State) (e : E) : State :=
  ∑ i ∈ side e, u i

/-- Push forward a joint edge weight to its labelled relative site table. -/
noncomputable def siteTable [DecidableEq I] [DecidableEq E] (side : E → Finset I)
    (w : (E → State) → ℝ) (x : I → State) : ℝ :=
  ∑ z, if pattern side z = x then w z else 0

/-- Agreement of equality partitions after the state names are erased. -/
def SamePartition {J A : Type*} (x y : J → A) : Prop :=
  ∀ i j, x i = x j ↔ y i = y j

/-- Include the reference taxon with normalized state zero. -/
def anchored {J : Type*} (x : J → State) : Option J → State := fun j => j.elim 0 x

/-- The input to a single-site statistic consists only of the partition blocks. -/
def PartitionObservable (u : I → State) : Prop :=
  ∀ x y, SamePartition (anchored x) (anchored y) → kernel u x = kernel u y

/-- Mass of the unlabelled equality partition represented by a pattern. -/
noncomputable def partitionMass [DecidableEq I] (p : (I → State) → ℝ) (x : I → State) : ℝ := by
  classical exact ∑ y, if SamePartition (anchored x) (anchored y) then p y else 0

/-- The equality relation observed at a site, as a finite array of bits. -/
abbrev Code (J : Type*) := (Option J × Option J) → Bool

def code (x : I → State) : Code I :=
  fun ij => decide (anchored x ij.1 = anchored x ij.2)

/-- All Boolean relation tables are allowed as indices; unrealized bins have zero mass. -/
noncomputable def bins [DecidableEq I] (p : (I → State) → ℝ) (k : Code I) : ℝ :=
  ∑ x, if code x = k then p x else 0

/-- Uniform average of a score over the normalized patterns in the same partition bin. -/
noncomputable def binAverage [DecidableEq I] (f : (I → State) → ℝ) (x : I → State) : ℝ :=
  bins f (code x) / bins (fun _ => 1) (code x)

def Identifiable [DecidableEq I] (f : (I → State) → ℝ) : Prop :=
  ∀ p q : (I → State) → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) →
    (∑ x, p x) = 1 → (∑ x, q x) = 1 → partitionMass p = partitionMass q →
    ∑ x, p x * f x = ∑ x, q x * f x

end FourState
