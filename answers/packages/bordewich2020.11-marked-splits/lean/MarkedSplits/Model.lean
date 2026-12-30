module

public import MarkedSplits.Defs

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

def kept (G : Graph) : Finset Arc :=
  G.arcs.filter fun e => (pre G.arcs e.2).card ≤ 1

def labels (X : Finset ℕ) := insert plant (tips X)

def block (G : Graph) (X : Finset ℕ) (a : V) : Finset V :=
  (labels X).filter fun b => undirected (kept G) (labelVertex G a) (labelVertex G b)

def avoid (A : Finset Arc) (v : V) : Finset Arc :=
  A.filter fun e => e.1 ≠ v ∧ e.2 ≠ v

def thin (A : Finset Arc) : Prop := ∀ v, (pre A v).card ≤ 1

def top (A : Finset Arc) (v : V) : Prop := ∀ u, (u,v) ∉ A

def laminar (F : Forest) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def project (F : Forest) (R : Finset V) : Forest := F.image (· ∩ R)

def tests (Q : Profile) : Forest := insert ∅ (insert (tips Q.taxa)
  (((Q.rows 0).image tips) ∪ (tips Q.taxa).image fun v => {v}))

def tops (G : Graph) : Finset V :=
  G.vertices.filter fun v => v ≠ G.root ∧ top (kept G) v

def cuts (H : Coloured) (X : Finset ℕ) : Forest :=
  (tops H.G).image fun v => tips (desc (H.paths 0) X v)

def pick (C : Finset V) : V := if h : C.Nonempty then h.choose else plant

def representative (F : Forest) (a : V) : V :=
  if h : ∃ C ∈ F, a ∈ C then pick h.choose else a

def reps (P Q : Profile) (F : Forest) : Finset V := F.image pick ∪ tips (Q.taxa \ P.taxa)

def sameSide (T : Forest) (a b : V) : Prop := ∀ C ∈ T, (a ∈ C ↔ b ∈ C)

def reconstruct (Y : Finset ℕ) (F T : Forest) : Forest :=
  (labels Y).image fun a => (labels Y).filter fun b =>
    sameSide T (representative F a) (representative F b)

def candidates (P Q : Profile) (F : Forest) : Finset Forest :=
  (project (tests Q) (reps P Q F)).powerset.image (reconstruct Q.taxa F)

def forks (G : Graph) (A : Finset Arc) : Finset V :=
  G.vertices.filter fun v => 2 ≤ (post A v).card

def live (A : Finset Arc) (X : Finset ℕ) : Finset Arc :=
  A.filter fun e => ∃ x ∈ X, reaches A e.2 (.inl x)

def recording (X : Finset ℕ) (H : Coloured) : Profile :=
  ⟨X, fun i => clades H.G (H.paths i) X⟩

def spanning (G : Graph) (A : Finset Arc) : Prop :=
  A ⊆ G.arcs ∧ thin A ∧ ∀ v ∈ G.vertices, reaches A G.root v

def markerStep (H : Coloured) (X : Finset ℕ) (p c u : V) (z : ℕ)
    (T : Fin 4 → Finset Arc) : Coloured :=
  ⟨insertMarker H.G p c u (.inl z), fun i =>
    live (extendImage (T i) p c u (.inl z)) (insert z X)⟩

structure Fresh (G : Graph) (p c u z : V) : Prop where
  arc : (p,c) ∈ G.arcs
  ends : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices
  new₁ : u ∉ G.vertices
  new₂ : z ∉ G.vertices
  distinct : u ≠ z

end MarkedSplits
