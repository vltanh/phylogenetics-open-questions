module

public import QuartetBlob.ChartDefs

set_option autoImplicit false

@[expose] public section

namespace QuartetBlob

variable {n : ℕ}

open Finset

def encloses (p q : Chord) := p.1 ≤ q.1 ∧ q.2 ≤ p.2

abbrev Side (P : Drawing) := {e : Chord // e ∈ P}

abbrev Vertex (P : Drawing) := Option (Side P)

variable (P : Drawing)

def leastInterval (D : Chord → Prop) (v : Vertex P) :=
  match v with
  | none => ∀ d ∈ P, ¬ D d
  | some e => D e.val ∧ ∀ d ∈ P, D d → encloses d e.val

noncomputable def locate (D : Chord → Prop) : Vertex P :=
  Classical.epsilon (leastInterval P D)

noncomputable def parentOf (d : Side P) : Vertex P :=
  locate P fun e => e ≠ d.val ∧ encloses e d.val

noncomputable def leafAt (w : Switch) (x : Gap n) :=
  locate P fun e => coversCopy w e x

def edgeOf (d : Side P) (x y : Vertex P) :=
  (x = some d ∧ y = parentOf P d) ∨ (y = some d ∧ x = parentOf P d)

def linked (x y : Vertex P) := ∃ d : Side P, edgeOf P d x y

def afterCut (e : Side P) (x y : Vertex P) := ∃ d : Side P, d ≠ e ∧ edgeOf P d x y

def rootSide (e : Side P) (v : Vertex P) := Relation.ReflTransGen (afterCut P e) none v

def treeQuartet (w : Switch) (a b c d : Gap n) :=
  ∃ e : Side P,
    (¬rootSide P e (leafAt P w a) ∧ ¬rootSide P e (leafAt P w b) ∧
      rootSide P e (leafAt P w c) ∧ rootSide P e (leafAt P w d)) ∨
    (¬rootSide P e (leafAt P w c) ∧ ¬rootSide P e (leafAt P w d) ∧
      rootSide P e (leafAt P w a) ∧ rootSide P e (leafAt P w b))

def TreeLayout {X : Type} (q : Oracle X) (index : Gap n ≃ X) (entry : Entry) :=
  Polygon n entry.1 entry.2 ∧ ∀ a b c d, Spaced a b c d →
    ((∃ w, treeQuartet entry.1 w a b c d) ↔ q (index a) (index b) (index c) (index d))

end QuartetBlob
