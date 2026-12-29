module

public import Mathlib

@[expose] public section

/-! The oscillation uses only off-diagonal coordinates. -/
namespace StickyStar

abbrev Array (X : Type*) := X → X → ℝ
abbrev Edge (X : Type*) := {p : X × X // p.1 ≠ p.2}

instance edgeNonempty {X : Type*} [Nontrivial X] : Nonempty (Edge X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨⟨(a,b), hab⟩⟩

def Symmetric {X : Type*} (v : Array X) : Prop := ∀ a b, v a b = v b a

def Ultrametric {X : Type*} (v : Array X) : Prop :=
  Symmetric v ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    v a b ≤ max (v a c) (v b c)

noncomputable def fmax {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def fmin {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

noncomputable def oscillation {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) : ℝ :=
  fmax (fun e : Edge X => v e.1.1 e.1.2) -
    fmin (fun e : Edge X => v e.1.1 e.1.2)

noncomputable def distance {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v u : Array X) : ℝ := oscillation (fun a b => v a b - u a b)

def Active {X : Type*} (r a b : X) : Prop := r ≠ a ∧ r ≠ b ∧ a ≠ b

noncomputable def tripleSum {X : Type*} [Fintype X] (f : X → X → X → ℝ) : ℝ := by
  classical
  exact ∑ r, ∑ a, ∑ b, if Active r a b then f r a b else 0

instance incidentNonempty {X : Type*} [Nontrivial X] (r : X) :
    Nonempty {x : X // x ≠ r} := by
  obtain ⟨x, hx⟩ := exists_ne r
  exact ⟨⟨x, hx⟩⟩

noncomputable def rootMin {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) (r : X) : ℝ := fmin (fun x : {x : X // x ≠ r} => v r x.1)

def triOsc (x y z : ℝ) : ℝ := max x (max y z) - min x (min y z)

noncomputable def triangleSum {X : Type*} [Fintype X] (v : Array X) : ℝ :=
  tripleSum (fun r a b => triOsc (v r a) (v r b) (v a b))

noncomputable def supportSum {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (v : Array X) : ℝ := tripleSum (fun r a b => v a b - rootMin v r)

abbrev Family (X : Type*) := X → X → X → Array X
abbrev ScalarFamily (X : Type*) := X → X → X → ℝ

/-- Each active sample has its minimum on the designated cherry and its maximum
on every pair incident to the designated outgroup. -/
structure Extremes {X : Type*} (U : Family X) (low high : ScalarFamily X) : Prop where
  lower : ∀ r a b, Active r a b → ∀ x y, x ≠ y → low r a b ≤ U r a b x y
  upper : ∀ r a b, Active r a b → ∀ x y, x ≠ y → U r a b x y ≤ high r a b
  cherry : ∀ r a b, Active r a b → U r a b a b = low r a b
  root : ∀ r a b, Active r a b → ∀ x, x ≠ r → U r a b r x = high r a b

noncomputable def objective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (U : Family X) (w : ScalarFamily X) (v : Array X) : ℝ :=
  tripleSum (fun r a b => w r a b * (distance v (U r a b))^2)

noncomputable def coefficientError {X : Type*} [Fintype X]
    (w low high : ScalarFamily X) : ℝ :=
  tripleSum (fun r a b => |2 * w r a b * (high r a b - low r a b) - 2|)

/-- An ordered triple of distinct labels. -/
abbrev Frame (X : Type*) := Fin 3 ↪ X

def frameAction {X : Type*} (σ : Equiv.Perm X) (t : Frame X) : Frame X :=
  t.trans σ.toEmbedding

/-- Relabel the coordinates by the inverse permutation. -/
def relabel {X : Type*} (σ : Equiv.Perm X) (u : Array X) : Array X :=
  fun a b => u (σ.symm a) (σ.symm b)

def localSupport {X : Type*} (v : Array X) (r a b : X) : ℝ :=
  v a b - min (v r a) (v r b)

noncomputable def orbitObjective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (u v : Array X) : ℝ :=
  (∑ σ : Equiv.Perm X, (distance v (relabel σ u))^2) /
    (Fintype.card (Equiv.Perm X) : ℝ)

/-- Each coordinate relabeling preserves the law. -/
def Exchangeable {X : Type*} (μ : MeasureTheory.Measure (Array X)) : Prop :=
  ∀ σ : Equiv.Perm X, MeasureTheory.MeasurePreserving (relabel σ) μ μ

noncomputable def populationObjective {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (μ : MeasureTheory.Measure (Array X)) (v : Array X) : ℝ :=
  ∫ u, (distance v u)^2 ∂μ

noncomputable def meanRange {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (μ : MeasureTheory.Measure (Array X)) : ℝ := ∫ u, oscillation u ∂μ

noncomputable def combHeight {n : ℕ} (r a b x : Fin n) : ℝ :=
  if x = r then 2 else if x = a ∨ x = b then 1
  else 1 + ((x.val : ℝ)+1)/((n : ℝ)+1)

noncomputable def combFamily (n : ℕ) : Family (Fin n) :=
  fun r a b x y => max (combHeight r a b x) (combHeight r a b y)

end StickyStar
