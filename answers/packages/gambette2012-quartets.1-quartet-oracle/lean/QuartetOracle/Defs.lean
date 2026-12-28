import Mathlib

/-! Definitions only. A quartet is represented by two walks in complementary
vertex sets; deleting loops from each walk gives the usual two disjoint paths.
The graph operations below are literal adjacency relations, not oracle axioms. -/

namespace QuartetOracle

abbrev Graph (V : Type) := V → V → Prop

inductive Reach {V : Type} (E : Graph V) (P : V → Prop) : V → V → Prop
  | refl {x : V} : P x → Reach E P x x
  | tail {x y z : V} : Reach E P x y → E y z → P z → Reach E P x z

def Quartet {V : Type} (E : Graph V) (a b c d : V) : Prop :=
  ∃ P : V → Prop, Reach E P a b ∧ Reach E (fun x => ¬ P x) c d

def Connected {V : Type} (E : Graph V) : Prop :=
  ∀ x y, Reach E (fun _ => True) x y

def Glue {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W) :
    Graph (Sum V W)
  | .inl x, .inl y => E x y
  | .inr x, .inr y => F x y
  | .inl x, .inr y => x = p ∧ y = q
  | .inr x, .inl y => x = q ∧ y = p

def GlueForm {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
    (P : Sum V W → Prop) : Sum V W → Sum V W → Prop
  | .inl x, .inl y => Reach E (fun z => P (.inl z)) x y
  | .inr x, .inr y => Reach F (fun z => P (.inr z)) x y
  | .inl x, .inr y =>
      Reach E (fun z => P (.inl z)) x p ∧ Reach F (fun z => P (.inr z)) q y
  | .inr x, .inl y =>
      Reach F (fun z => P (.inr z)) x q ∧ Reach E (fun z => P (.inl z)) p y

/-- Four arbitrary connected pendant pieces attached to the displayed core.
Their internal graphs can contain any number of further blobs. -/
def StarFour {V A B C D : Type} (E : Graph V) (FA : Graph A) (FB : Graph B)
    (FC : Graph C) (FD : Graph D) (pa pb pc pd : V) (qa : A) (qb : B)
    (qc : C) (qd : D) : Graph (Sum (Sum (Sum (Sum V A) B) C) D) :=
  Glue (Glue (Glue (Glue E FA pa qa) FB (.inl pb) qb)
    FC (.inl (.inl pc)) qc) FD (.inl (.inl (.inl pd))) qd

/-- The old vertices have adjacency `E`; `none` is the one new vertex. -/
def Subdivided {V : Type} (E : Graph V) (p q : V) : Graph (Option V)
  | some x, some y => E x y
  | some x, none => x = p ∨ x = q
  | none, some y => y = p ∨ y = q
  | none, none => False

def Suppressed {V : Type} (E : Graph V) (p q : V) : Graph V :=
  fun x y => E x y ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)

def EliminateForm {V : Type} (E : Graph V) (p q : V) (P : V → Prop) :
    Option V → Option V → Prop
  | some x, some y => Reach (Suppressed E p q) P x y
  | some x, none => ∃ z, (z = p ∨ z = q) ∧ Reach (Suppressed E p q) P x z
  | none, some y => ∃ z, (z = p ∨ z = q) ∧ Reach (Suppressed E p q) P z y
  | none, none => True

structure Query where
  V : Type
  E : Graph V
  a : V
  b : V
  c : V
  d : V

def Query.valid (Q : Query) : Prop := Quartet Q.E Q.a Q.b Q.c Q.d

def query {V : Type} (E : Graph V) (a b c d : V) : Query := ⟨V, E, a, b, c, d⟩

/-- Each constructor is a checkable adjacency-level rewrite.  In particular,
`rename` requires an actual bijection, not a promise that answers coincide. -/
inductive Reduction : Query → Query → Prop
  | suppress {V : Type} (E : Graph V) (p q a b c d : V) :
      Reduction (query (Subdivided E p q) (some a) (some b) (some c) (some d))
        (query (Suppressed E p q) a b c d)
  | prune {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
      (a b c d : V) :
      Reduction (query (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inl d))
        (query E a b c d)
  | move {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
      (a b c : V) (d : W) (hF : Connected F) :
      Reduction (query (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inr d))
        (query E a b c p)
  | rename (Q R : Query) (e : Q.V ≃ R.V)
      (hE : ∀ x y, Q.E x y ↔ R.E (e x) (e y))
      (ha : e Q.a = R.a) (hb : e Q.b = R.b)
      (hc : e Q.c = R.c) (hd : e Q.d = R.d) : Reduction Q R
  | flipFirst (Q : Query) (hE : Symmetric Q.E) :
      Reduction Q (query Q.E Q.b Q.a Q.c Q.d)
  | flipSecond (Q : Query) (hE : Symmetric Q.E) :
      Reduction Q (query Q.E Q.a Q.b Q.d Q.c)
  | swapPairs (Q : Query) : Reduction Q (query Q.E Q.c Q.d Q.a Q.b)

inductive Trace : Query → Query → Prop
  | refl (Q : Query) : Trace Q Q
  | tail {Q R S : Query} : Trace Q R → Reduction R S → Trace Q S

/-- Literal finite connectivity in one side of a subset certificate. -/
def SubsetCertificate {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) (S : Finset V) : Prop :=
  Reach E (fun x => x ∈ S) a b ∧ Reach E (fun x => x ∉ S) c d

def Exhaustive {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) : Prop :=
  ∃ S ∈ (Finset.univ : Finset V).powerset, SubsetCertificate E a b c d S

/-- These are checked integer counts, not a definition of a network. -/
structure BlobCounts where
  degreeTwo : ℕ
  degreeThree : ℕ
  vertices : ℕ
  edges : ℕ
  rank : ℕ
  vertexCount : vertices = degreeTwo + degreeThree
  handshaking : 2 * edges = 2 * degreeTwo + 3 * degreeThree
  euler : edges + 1 = vertices + rank

end QuartetOracle
