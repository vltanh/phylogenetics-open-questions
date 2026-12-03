import Mathlib

/-!
Coordinate definitions for the clades occurring in a finite tropical hull.
Only off-diagonal entries are used. No graph-realization theorem is assumed here.
-/

namespace CladeClosure

abbrev Dissimilarity (X : Type*) := X → X → ℝ

def IsUltrametric {X : Type*} (u : Dissimilarity X) : Prop :=
  (∀ a b, u a b = u b a) ∧
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u a b ≤ max (u a c) (u b c)

def HasPair {X : Type*} (C : Finset X) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b

def IsClade {X : Type*} (u : Dissimilarity X) (C : Finset X) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
    ∀ x ∈ C, ∀ y, y ∉ C → u a b < u x y

def internalPairs {X : Type*} [DecidableEq X] (C : Finset X) : Finset (X × X) :=
  (C.product C).filter (fun p => p.1 ≠ p.2)

theorem internalPairs_nonempty {X : Type*} [DecidableEq X]
    {C : Finset X} (hC : HasPair C) : (internalPairs C).Nonempty := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  exact ⟨(a, b), by simp [internalPairs, ha, hb, hab]⟩

noncomputable def height {X : Type*} [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) (hC : HasPair C) : ℝ :=
  (internalPairs C).sup' (internalPairs_nonempty hC) (fun p => u p.1 p.2)

noncomputable def finiteMax {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def tropical {I X : Type*} [Fintype I] [Nonempty I]
    (U : I → Dissimilarity X) (weights : I → ℝ) : Dissimilarity X :=
  fun a b => finiteMax (fun j => weights j + U j a b)

def InHull {I X : Type*} [Fintype I] [Nonempty I]
    (U : I → Dissimilarity X) (w : Dissimilarity X) : Prop :=
  ∃ weights : I → ℝ, ∀ a b, a ≠ b → w a b = tropical U weights a b

noncomputable def canonical {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    (U : I → Dissimilarity X) (C : Finset X) (hC : HasPair C) : Dissimilarity X :=
  tropical U (fun j => -height (U j) C hC)

noncomputable def treeClosure {X : Type*} [Fintype X] [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) : Finset X := by
  classical
  exact if hC : HasPair C then
    Finset.univ.filter (fun y => ∀ x ∈ C, x = y ∨ u x y ≤ height u C hC)
  else C

noncomputable def hullClosure {I X : Type*} [Fintype I] [Nonempty I]
    [Fintype X] [DecidableEq X] (U : I → Dissimilarity X) (C : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ∀ j, x ∈ treeClosure (U j) C)

def crossPairs {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X) : Finset (X × X) := C.product (Finset.univ \ C)

theorem crossPairs_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset X} (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    (crossPairs C).Nonempty := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  rcases hproper with ⟨y, hy⟩
  exact ⟨(a, y), by simp [crossPairs, ha, hy]⟩

noncomputable def separation {X : Type*} [Fintype X] [DecidableEq X]
    (u : Dissimilarity X) (C : Finset X) (hC : HasPair C)
    (hproper : ∃ y, y ∉ C) : ℝ :=
  (crossPairs C).inf' (crossPairs_nonempty hC hproper) (fun p => u p.1 p.2) -
    height u C hC

noncomputable def coatom {X : Type*} [Fintype X] [DecidableEq X]
    (a : X) : Finset X := Finset.univ.erase a

def coatomMetric {X : Type*} [DecidableEq X] (i : X) : Dissimilarity X :=
  fun a b => if a = i ∨ b = i then 2 else 1

def cladeMetric {X : Type*} [DecidableEq X] (C : Finset X) : Dissimilarity X :=
  fun a b => if a ∈ C ∧ b ∈ C then 1 else 2

def universalWeights {X : Type*} [DecidableEq X] (C : Finset X) (i : X) : ℝ :=
  if i ∈ C then -1 else 0

end CladeClosure
