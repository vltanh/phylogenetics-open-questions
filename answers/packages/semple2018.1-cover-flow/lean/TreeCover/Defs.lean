module
public import Mathlib

/-! Marked acyclic digraphs encode the complete network and its individual pieces.
Vertices use an arbitrary topological numbering. -/
@[expose] public section
namespace TreeCover
open Finset
abbrev Arc (n : ℕ) := Fin n × Fin n

structure Instance (n : ℕ) where
  vertices : Finset (Fin n)
  edges : Finset (Arc n)
  marks : Finset (Fin n)

variable {n : ℕ}

def indeg (E : Finset (Arc n)) (v : Fin n) : ℕ :=
  (E.filter (fun e => e.2 = v)).card

def outdeg (E : Finset (Arc n)) (v : Fin n) : ℕ :=
  (E.filter (fun e => e.1 = v)).card

def Binary (I : Instance n) : Prop :=
  I.vertices.Nonempty ∧
  (∀ e ∈ I.edges, e.1 ∈ I.vertices ∧ e.2 ∈ I.vertices ∧ e.1 < e.2) ∧
  I.marks = I.vertices.filter (fun v => outdeg I.edges v = 0) ∧
  ∃ ρ ∈ I.vertices, indeg I.edges ρ = 0 ∧
    (outdeg I.edges ρ = 2 ∨ I.vertices = {ρ}) ∧
    ∀ v ∈ I.vertices, v ≠ ρ →
      (indeg I.edges v, outdeg I.edges v) ∈ ([(1,0), (1,2), (2,1)] : List (ℕ × ℕ))

def Reach (E : Finset (Arc n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun x y => (x,y) ∈ E)

def Linked (E : Finset (Arc n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun x y => (x,y) ∈ E ∨ (y,x) ∈ E)

def IsBridge (E : Finset (Arc n)) (e : Arc n) : Prop :=
  e ∈ E ∧ ¬ Linked (E.erase e) e.1 e.2

noncomputable def internal (I : Instance n) : Finset (Arc n) := by
  classical
  exact I.edges.filter (fun e => ¬ IsBridge I.edges e)

noncomputable def piece (I : Instance n) (v : Fin n) : Instance n := by
  classical
  let C := I.vertices.filter (fun w => Linked (internal I) v w)
  exact ⟨C, I.edges.filter (fun e => e.1 ∈ C ∧ e.2 ∈ C),
    C.filter (fun w => w ∈ I.marks ∨ ∃ z, IsBridge I.edges (w,z))⟩

def Embedding (I : Instance n) (S : Finset (Arc n)) : Prop :=
  S ⊆ I.edges ∧ (∀ v ∈ I.vertices, indeg S v ≤ 1) ∧
  ∃ ρ ∈ I.vertices, indeg I.edges ρ = 0 ∧
    (∀ t ∈ I.marks, Reach S ρ t) ∧
    ∀ e ∈ S, Reach S ρ e.1 ∧ ∃ t ∈ I.marks, Reach S e.2 t

def Cover (I : Instance n) (k : ℕ) : Prop :=
  0 < k ∧ ∃ family : Fin k → Finset (Arc n),
    (∀ i, Embedding I (family i)) ∧ ∀ e ∈ I.edges, ∃ i, e ∈ family i

def retics (I : Instance n) : Finset (Fin n) :=
  I.vertices.filter (fun v => indeg I.edges v = 2)

def incomingRetic (I : Instance n) : Finset (Arc n) :=
  I.edges.filter (fun e => e.2 ∈ retics I)

noncomputable def level (I : Instance n) : ℕ :=
  I.vertices.sup (fun v => (retics (piece I v)).card)

noncomputable def switchings (I : Instance n) : Finset (Finset (Arc n)) := by
  classical
  exact I.edges.powerset.filter
    (fun S => ∀ v ∈ I.vertices, indeg S v = min 1 (indeg I.edges v))

noncomputable def trimmedMask (I : Instance n) (S : Finset (Arc n)) : Finset (Arc n) := by
  classical
  exact (S ∩ incomingRetic I).filter (fun e => ∃ t ∈ I.marks, Reach S e.2 t)

noncomputable def masks (I : Instance n) : Finset (Finset (Arc n)) :=
  (switchings I).image (trimmedMask I)

noncomputable def countMaskCovers {α : Type} [DecidableEq α]
    (required : Finset α) (family : Finset (Finset α)) (k : ℕ) : ℤ :=
  ∑ allowed ∈ required.powerset, (-1 : ℤ) ^ (required \ allowed).card *
    (((family.filter (fun M => M ⊆ allowed)).card : ℤ) ^ k)

noncomputable def localCount (I : Instance n) (k : ℕ) : ℤ :=
  countMaskCovers (incomingRetic I) (masks I) k

def IncomparableArcs (I : Instance n) (A : Finset (Arc n)) : Prop :=
  A ⊆ I.edges ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Reach I.edges e.2 f.1

end TreeCover
