import Mathlib

/-! Standalone definitions. Empty leaves are temporary pruning markers; `tidy`
removes them and suppresses unary vertices. No research theorem is imported. -/
namespace SpeciesRemovalKernel

inductive Tree (α : Type*) where
  | empty : Tree α
  | tip : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree
variable {α : Type*} [DecidableEq α]

def support : Tree α → Finset α
  | empty => ∅
  | tip x => {x}
  | fork l r => support l ∪ support r

def keep : Tree α → Finset α → Tree α
  | empty, _ => empty
  | tip x, K => if x ∈ K then tip x else empty
  | fork l r, K => fork (keep l K) (keep r K)

def join : Tree α → Tree α → Tree α
  | empty, r => r
  | l, empty => l
  | l, r => fork l r

def tidy : Tree α → Tree α
  | empty => empty
  | tip x => tip x
  | fork l r => join (tidy l) (tidy r)

def ofList : List α → Tree α
  | [] => empty
  | x :: xs => fork (tip x) (ofList xs)

noncomputable def bundle (A : Finset α) : Tree α := ofList A.toList

def combine : List (Tree α) → Tree α
  | [] => empty
  | t :: ts => fork t (combine ts)

inductive Subtree : Tree α → Tree α → Prop where
  | here (t) : Subtree t t
  | left {t l r} : Subtree t l → Subtree t (fork l r)
  | right {t l r} : Subtree t r → Subtree t (fork l r)

/-- A species branching separates the two nonempty gene-descendant sets.
For a singly labelled species tree this is exactly incomparable LCA images. -/
def Sep : Tree α → Finset α → Finset α → Prop
  | empty, _, _ => False
  | tip _, _, _ => False
  | fork l r, A, B =>
      (A ⊆ support l ∧ B ⊆ support r) ∨
      (A ⊆ support r ∧ B ⊆ support l) ∨ Sep l A B ∨ Sep r A B

def Good (S : Tree α) (A B : Finset α) : Prop :=
  A = ∅ ∨ B = ∅ ∨ (A ∩ B).Nonempty ∨ Sep S A B

/-- No non-apparent duplication, with empty-child pruning made explicit. -/
def MD (S : Tree α) : Tree α → Prop
  | empty => True
  | tip _ => True
  | fork l r => MD S l ∧ MD S r ∧ Good S (support l) (support r)

def Unique : Tree α → Prop
  | empty => True
  | tip _ => True
  | fork l r => Unique l ∧ Unique r ∧ Disjoint (support l) (support r)

def NoUnary : Tree α → Prop
  | empty => True
  | tip _ => True
  | fork l r => l ≠ empty ∧ r ≠ empty ∧ NoUnary l ∧ NoUnary r

end Tree

abbrev Literal (n : ℕ) := Bool × Fin n
abbrev Taxon (n : ℕ) := Literal n ⊕ (Fin (n + 1) ⊕ Fin 5)
abbrev Formula (n : ℕ) := List (Finset (Literal n))

def pos {n} (i : Fin n) : Taxon n := Sum.inl (true, i)
def neg {n} (i : Fin n) : Taxon n := Sum.inl (false, i)
def guard {n} (i : Fin (n + 1)) : Taxon n := Sum.inr (Sum.inl i)
def a {n} : Taxon n := Sum.inr (Sum.inr 0)
def b {n} : Taxon n := Sum.inr (Sum.inr 1)
def c {n} : Taxon n := Sum.inr (Sum.inr 2)
def d {n} : Taxon n := Sum.inr (Sum.inr 3)
def h {n} : Taxon n := Sum.inr (Sum.inr 4)

def P (n) : Finset (Taxon n) := Finset.univ.image pos
def N (n) : Finset (Taxon n) := Finset.univ.image neg
def Z (n) : Finset (Taxon n) := Finset.univ.image guard
def clauseTaxa {n} (C : Finset (Literal n)) : Finset (Taxon n) :=
  C.image Sum.inl

open Tree

noncomputable def leftSpecies (n) : Tree (Taxon n) :=
  fork (bundle (P n)) (fork (bundle (Z n)) (fork (tip a) (tip c)))
noncomputable def rightSpecies (n) : Tree (Taxon n) :=
  fork (bundle (N n)) (fork (tip b) (tip d))
noncomputable def baseSpecies (n) : Tree (Taxon n) := fork (leftSpecies n) (rightSpecies n)
noncomputable def species (n) : Tree (Taxon n) := fork (tip h) (baseSpecies n)

noncomputable def variableBlock {n} (i : Fin n) : Tree (Taxon n) :=
  fork (fork (tip (pos i)) (tip (neg i))) (bundle (Z n))

noncomputable def clauseBlock {n} (C : Finset (Literal n)) : Tree (Taxon n) :=
  fork (keep (baseSpecies n) (clauseTaxa C ∪ {a, b}))
       (keep (baseSpecies n) (clauseTaxa C ∪ {c, d}))

noncomputable def blocks {n} (F : Formula n) : List (Tree (Taxon n)) :=
  baseSpecies n :: (List.ofFn variableBlock ++ F.map clauseBlock)
def wrap {n} (t : Tree (Taxon n)) : Tree (Taxon n) := fork (tip h) t
noncomputable def gene {n} (F : Formula n) : Tree (Taxon n) := combine ((blocks F).map wrap)
def survivors {n} (D : Finset (Taxon n)) : Finset (Taxon n) := Finset.univ \ D
def Feasible {n} (F : Formula n) (D : Finset (Taxon n)) : Prop :=
  D.card ≤ n ∧ MD (species n) (keep (gene F) (survivors D))

def Satisfies {n} (F : Formula n) (σ : Fin n → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, σ l.2 = l.1
def deletions {n} (σ : Fin n → Bool) : Finset (Taxon n) :=
  Finset.univ.image (fun i => if σ i then neg i else pos i)
def decode {n} (D : Finset (Taxon n)) (i : Fin n) : Bool := decide (pos i ∉ D)

abbrev FormulaInput := Σ n, Formula n
structure RemovalInput where
  n : ℕ
  S : Tree (Taxon n)
  G : Tree (Taxon n)
  budget : ℕ

noncomputable def reduce (x : FormulaInput) : RemovalInput :=
  ⟨x.1, species x.1, gene x.2, x.1⟩
def SATLanguage (x : FormulaInput) : Prop := ∃ σ, Satisfies x.2 σ
def RemovalLanguage (x : RemovalInput) : Prop :=
  Unique x.S ∧ support x.S = Finset.univ ∧ support x.G = Finset.univ ∧
    ∃ D : Finset (Taxon x.n), D.card ≤ x.budget ∧ MD x.S (keep x.G (survivors D))
def combinedParameter (x : RemovalInput) : ℕ := x.budget + Fintype.card (Taxon x.n)

/-- The polynomial-time predicate is an explicit complexity interface. The new
reduction and its size bound are concrete; the published SAT compression lower
bound and closure of polynomial time are supplied as named hypotheses. -/
def HasPolyCompression {I : Type*} (L : I → Prop) (parameter : I → ℕ)
    (polytime : (I → List Bool) → Prop) : Prop :=
  ∃ (f : I → List Bool) (A : Set (List Bool)) (C d : ℕ), polytime f ∧
    (∀ x, L x ↔ f x ∈ A) ∧ ∀ x, (f x).length ≤ C * (parameter x + 1)^d

end SpeciesRemovalKernel
