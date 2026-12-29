module

public import TemporalRefinement.Statements

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


abbrev Link := ℕ × ℕ
abbrev Links := Finset Link

def sources (E : Links) := E.image Prod.fst
def sinks (P : Profile) (E : Links) := P.taxa \ sources E
def path (E : Links) (x y : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ E) x y

def up (P : Profile) (x y : ℕ) : Prop := ∀ t ∈ P.rows, ∀ C ∈ t, x ∈ C → y ∈ C
def sig (P : Profile) (x : ℕ) := (P.rows.biUnion id).filter (x ∈ ·)
def level (P : Profile) (x : ℕ) := (sig P x).card

def breaks (C : Finset ℕ) (e : Link) := e.1 ∉ C ∧ e.2 ∈ C

structure Tracks (P : Profile) (E : Links) : Prop where
  ends : ∀ e ∈ E, e.1 ∈ P.taxa ∧ e.2 ∈ P.taxa
  forward : ∀ e ∈ E, e.1 ≠ e.2 ∧ up P e.1 e.2
  out : Set.InjOn Prod.fst (E : Set Link)
  inc : Set.InjOn Prod.snd (E : Set Link)

def SparseCuts (P : Profile) (E : Links) : Prop :=
  ∀ t ∈ P.rows, ∀ C ∈ t, ∀ e ∈ E, ∀ f ∈ E, breaks C e → breaks C f → e = f

def Dirty (P : Profile) (E : Links) (a b : ℕ) : Prop :=
  path E a b ∧ ∃ t ∈ P.rows, ∃ C ∈ t, ∃ D ∈ t, a ∉ C ∧ b ∈ C ∧ b ∈ D ∧
    ∃ z ∈ C, z ∉ D ∧ ¬ (path E a z ∧ path E z b)

def Clean (P : Profile) (E : Links) : Prop := ∀ a b, ¬ Dirty P E a b

def sides (P : Profile) (E : Links) : Row :=
  (sinks P E).image fun z => P.taxa.filter fun x => path E x z

def splits (C A : Finset ℕ) : Prop := ∃ x ∈ A, ∃ y ∈ A, x ∉ C ∧ y ∈ C

structure Chart (P : Profile) (S : Row) (f : ℕ → ℕ) : Prop where
  inside : ∀ A ∈ S, A ⊆ P.taxa
  cover : ∀ x ∈ P.taxa, ∃ A ∈ S, x ∈ A
  apart : ∀ A ∈ S, ∀ B ∈ S, ∀ x ∈ A, x ∈ B → A = B
  order : ∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y → up P x y
  single : ∀ t ∈ P.rows, ∀ C ∈ t, ∀ A ∈ S, ∀ B ∈ S, splits C A → splits C B → A = B
  interval : ∀ t ∈ P.rows, ∀ C ∈ t, ∀ D ∈ t, ∀ A ∈ S, ∀ a ∈ A, ∀ b ∈ A,
    f a ≤ f b → a ∉ C → b ∈ C → b ∈ D → ∀ z ∈ C, z ∉ D → z ∈ A ∧ f a ≤ f z ∧ f z ≤ f b

def lower (f : ℕ → ℕ) (A : Finset ℕ) (x : ℕ) := A.filter fun i => f i ≤ f x
def upper (f : ℕ → ℕ) (A : Finset ℕ) (x : ℕ) := A.filter fun i => f x ≤ f i
def nearEnds (S : Row) (f : ℕ → ℕ) (k : ℕ) :=
  S.biUnion fun A => A.filter fun x =>
    (lower f A x).card ≤ k+1 ∨ (upper f A x).card ≤ k+1

def chartBound (k : ℕ) := 5*k + 5*(5*k)^2
def rankBranches (k : ℕ) := chartBound k * (2*(k+1))

structure Supports (m : Bool) (P : Profile) (G : Graph) (p : ℕ → V) : Prop where
  shape : Fits m G P.taxa Sum.inl
  reduce : Reduced P
  rows : ∀ t ∈ P.rows, Displays G P.taxa t
  parent : ∀ x ∈ P.taxa, pre G.arcs (Sum.inl x) = {p x}

def ordinary (P : Profile) (G : Graph) (p : ℕ → V) :=
  P.taxa.filter fun x => (pre G.arcs (p x)).card ≤ 1

def naturalLinks (P : Profile) (G : Graph) (p : ℕ → V) : Links :=
  ((ordinary P G p) ×ˢ (ordinary P G p)).filter fun e => (p e.1,p e.2) ∈ G.arcs

def Marked (P : Profile) (t : Row) (B : Finset ℕ) : Prop :=
  ∀ C ∈ insert P.taxa t, 2 ≤ C.card →
    (∃ a ∈ C, a ∈ B) ∨ ∃ y ∈ C, ∃ z ∈ C, Shared P y z

def Traced (P : Profile) (U : Finset Row) (A : Finset ℕ) : Prop :=
  (∀ t ∈ P.rows, ∃ u ∈ U, t ⊆ u) ∧
  ∀ u ∈ U, RowOk P.taxa u ∧ ∀ C ∈ insert P.taxa u, ∃ a ∈ C, a ∈ A

end TemporalRefinement
