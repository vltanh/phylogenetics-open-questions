module
public import SparseSplits.Graph
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

instance finiteGraph (n r : ℕ) : Finite (Graph n r) := by
  let encode (N : Graph n r) := (N.root,N.leaf,N.hybrid,N.arcs)
  apply Finite.of_injective encode
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  simp [encode] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

abbrev Candidate (n : ℕ) := Σ r : Fin n, Graph n r
abbrev Panel (n m : ℕ) := Fin m → Split n
abbrev Groups (n m : ℕ) (ι : Type) := Fin m → Fin n → ι

variable {n m : ℕ} {ι : Type} [Fintype ι]

def Candidate.valid (N : Candidate n) (g : ℕ) : Prop := N.2.Valid g

def Candidate.explains (N : Candidate n) (Y : Panel n m) : Prop :=
  ∀ j, N.2.displays (Y j)

def agrees (x : Call n) (s : Split n) : Prop :=
  ∀ i, x i = none ∨ x i = some (s i)

def Candidate.clean (N : Candidate n) (X : Alignment n m) : Prop :=
  ∀ j, ∃ s, N.2.displays s ∧ agrees (X j) s

def conflicts (π : Groups n m ι) (X : Alignment n m) (Y : Panel n m) : Finset ι :=
  univ.filter (fun a => ∃ j i, π j i = a ∧ X j i ≠ none ∧ X j i ≠ some (Y j i))

def changed (π : Groups n m ι) (X Z : Alignment n m) : Finset ι :=
  univ.filter (fun a => ∃ j i, π j i = a ∧ X j i ≠ Z j i)

def sameMask (X Z : Alignment n m) : Prop :=
  ∀ j i, X j i = none ↔ Z j i = none

def Candidate.fits (N : Candidate n) (π : Groups n m ι) (X : Alignment n m) (b : ℕ) : Prop :=
  ∃ Y, N.explains Y ∧ (conflicts π X Y).card ≤ b

def networks (n g : ℕ) : Finset (Candidate n) :=
  (Set.univ : Set (Candidate n)).toFinite.toFinset.filter fun N => N.valid g

def feasible (g : ℕ) (π : Groups n m ι) (X : Alignment n m) (b : ℕ) :=
  (networks n g).filter fun N => N.fits π X b

def best (g : ℕ) (π : Groups n m ι) (X : Alignment n m) (b : ℕ) :=
  (feasible g π X b).filter fun N =>
    ∀ M ∈ feasible g π X b, N.1.val ≤ M.1.val

def forced (g : ℕ) (π : Groups n m ι) (X : Alignment n m) (b : ℕ)
    (property : Candidate n → Prop) : Prop :=
  ∀ M ∈ feasible g π X b, property M

def columnGroups (n m : ℕ) : Groups n m (Fin m) := fun j _ => j

def cellGroups (n m : ℕ) : Groups n m (Fin m × Fin n) := fun j i => (j,i)

def misses (N : Candidate n) (X : Alignment n m) : Finset (Fin m) :=
  univ.filter fun j => ¬∃ s, N.2.displays s ∧ agrees (X j) s

end SparseSplits
