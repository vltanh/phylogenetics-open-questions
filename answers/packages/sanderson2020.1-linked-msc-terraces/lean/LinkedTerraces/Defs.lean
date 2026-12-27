import Mathlib

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

def Positive {E : Type*} (x : E → ℝ) : Prop := ∀ e, 0 < x e
def Nonnegative {E : Type*} (x : E → ℝ) : Prop := ∀ e, 0 ≤ x e

def Binary {R E : Type*} (A : Matrix R E ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

def NonnegativeMatrix {R E : Type*} (A : Matrix R E ℝ) : Prop := ∀ i j, 0 ≤ A i j

def PositiveImage {R E : Type*} [Fintype E] (A : Matrix R E ℝ) : Set (R → ℝ) :=
  {t | ∃ x, Positive x ∧ A.mulVec x = t}

def ColumnCone {R E : Type*} [Fintype E] (A : Matrix R E ℝ) : Set (R → ℝ) :=
  {t | ∃ x, Nonnegative x ∧ A.mulVec x = t}

def ConeCertificate {R E F : Type*} [Fintype E] [Fintype F]
    (A : Matrix R E ℝ) (B : Matrix R F ℝ) : Prop :=
  ∃ C : Matrix F E ℝ, ∃ D : Matrix E F ℝ,
    NonnegativeMatrix C ∧ NonnegativeMatrix D ∧ A = B * C ∧ B = A * D

def smallStep {E : Type*} [Fintype E] (x r : E → ℝ) : ℝ :=
  1 / (1 + ∑ e, r e / x e)

def zeroInvisible {R E : Type*} [Fintype R] (B : Matrix R E ℝ) (y : E → ℝ) : E → ℝ := by
  classical
  exact fun j => if ∃ i, B i j = 1 then y j else 0

def rowSupport {R E : Type*} [Fintype E] (A : Matrix R E ℝ) (i : R) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => A i e = 1)

def columnSupport {R E : Type*} [Fintype R] (A : Matrix R E ℝ) (e : E) : Finset R := by
  classical
  exact Finset.univ.filter (fun i => A i e = 1)

def NestedColumns {R E : Type*} [Fintype R] (A : Matrix R E ℝ) : Prop :=
  ∀ e f, columnSupport A e ⊆ columnSupport A f ∨ columnSupport A f ⊆ columnSupport A e

def principalUpper {R E : Type*} [Fintype R] [Fintype E]
    (A : Matrix R E ℝ) (i : R) : Finset R := by
  classical
  exact Finset.univ.filter (fun j => rowSupport A i ⊆ rowSupport A j)

def mscProbability (σ : Fin 3) (t : ℝ) (k : Fin 3) : ℝ :=
  if k = σ then 1 - 2 * Real.exp (-t) / 3 else Real.exp (-t) / 3

def lawVector {R : Type*} (σ : R → Fin 3) (t : R → ℝ) : R → Fin 3 → ℝ :=
  fun i k => mscProbability (σ i) (t i) k

def ProbabilityFamily {R E : Type*} [Fintype E]
    (σ : R → Fin 3) (A : Matrix R E ℝ) : Set (R → Fin 3 → ℝ) :=
  lawVector σ '' PositiveImage A

def likelihood {R : Type*} [Fintype R] (n : R → Fin 3 → ℕ) (p : R → Fin 3 → ℝ) : ℝ :=
  ∏ i, ∏ k, (p i k)^(n i k)

def profile {R E : Type*} [Fintype R] [Fintype E]
    (n : R → Fin 3 → ℕ) (σ : R → Fin 3) (A : Matrix R E ℝ) : ℝ :=
  sSup (likelihood n '' ProbabilityFamily σ A)

def balancedFixture : Matrix (Fin 2) (Fin 2) ℝ := fun _ e => if e = 0 then 1 else 0
def orderedFixture : Matrix (Fin 2) (Fin 2) ℝ := fun i e => if e = 0 ∨ i = 1 then 1 else 0
def separationCounts : Fin 2 → Fin 3 → ℕ :=
  fun i k => if i = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 2 else 0)
def orderedLengths : Fin 2 → ℝ := fun _ => Real.log 2

/-- Standard clade representation of a rooted phylogenetic tree, possibly unresolved. -/
structure Hierarchy (α : Type*) [Fintype α] [DecidableEq α] where
  clusters : Finset (Finset α)
  root_mem : Finset.univ ∈ clusters
  singleton_mem : ∀ a, {a} ∈ clusters
  laminar : ∀ C ∈ clusters, ∀ D ∈ clusters,
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def IsMRCA {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (U C : Finset α) : Prop :=
  C ∈ T.clusters ∧ U ⊆ C ∧ ∀ D ∈ T.clusters, U ⊆ D → C ⊆ D

def mrca {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (U : Finset α) : Finset α := by
  classical
  exact if h : ∃ C, IsMRCA T U C then Classical.choose h else ∅

def InternalEdge {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α) :=
  {C : Finset α // C ∈ T.clusters ∧ 2 ≤ C.card ∧ C ≠ Finset.univ}

instance {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α) :
    Fintype (InternalEdge T) := by unfold InternalEdge; infer_instance

def separates {α : Type*} [DecidableEq α] (C : Finset α) (a b c : α) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∉ C

instance {α : Type*} [DecidableEq α] (C : Finset α) (a b c : α) : Decidable (separates C a b c) := by
  unfold separates
  infer_instance

def tripleIncidence {α R : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : R → α) : Matrix R (InternalEdge T) ℝ :=
  fun i e => if separates e.val (a i) (b i) (c i) then 1 else 0

/-- The internal induced-triple path is the interval between its two ancestral vertices. -/
def onTriplePath {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : α) (e : InternalEdge T) : Prop :=
  mrca T {a, b} ⊆ e.val ∧ e.val ⊂ mrca T {a, b, c}

instance {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α)
    (a b c : α) (e : InternalEdge T) : Decidable (onTriplePath T a b c e) := by
  unfold onTriplePath
  infer_instance

def triplePathLength {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : α) (length : InternalEdge T → ℝ) : ℝ :=
  ∑ e, if onTriplePath T a b c e then length e else 0

end LinkedTerraces
