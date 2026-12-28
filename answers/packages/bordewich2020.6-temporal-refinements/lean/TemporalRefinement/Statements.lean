module

public import TemporalRefinement.Defs

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

def Fan (t : Row) (A : Finset ℕ) : Prop :=
  ∀ C ∈ t, ∀ a ∈ A, a ∈ C → ∀ b ∈ A, b ∈ C → a ≠ b → A ⊆ C

def Width (P : Profile) (d : ℕ) : Prop :=
  ∀ t ∈ P.rows, ∀ A ⊆ P.taxa, Fan t A → A.card ≤ d

def freePairs (P : Profile) : Finset (ℕ × ℕ) :=
  (P.taxa ×ˢ P.taxa).filter fun z => Shared P z.1 z.2

def branches (m : Bool) (P : Profile) (k : ℕ) : Finset (ℕ × Finset ℕ) :=
  ((candidates P k).biUnion fun x => (mates P x).powerset.image (Prod.mk x)).filter
    fun p => Move m P p.1 p.2 ∧ p.2.card - 1 ≤ k

def branching (k d : ℕ) : ℕ := candidateBound k d * 2^(reachBound k d)


structure Base (G : Graph) : Prop where
  edges : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices
  root : G.root ∈ G.vertices
  zero : pre G.arcs G.root = ∅
  pos : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card

structure Fits (m : Bool) (G : Graph) (X : Finset ℕ) (p : ℕ → V) : Prop extends Base G where
  acyclic : ∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2
  child : treeChild G
  times : temporal G
  point : ∀ y ∈ X, p y ∈ G.vertices
  inj : Set.InjOn p X
  tip : ∀ v ∈ G.vertices, v ∈ X.image p ↔ post G.arcs v = ∅
  low : ∀ v ∈ G.vertices, (pre G.arcs v).card ≤ 1 → (post G.arcs v).Nonempty →
    (post G.arcs v).card = 2
  high : ∀ v ∈ G.vertices, 2 ≤ (pre G.arcs v).card →
    (post G.arcs v).card = 1 ∧ (m = true → (pre G.arcs v).card = 2)

def beneath (A : Finset Arc) (X : Finset ℕ) (p : ℕ → V) (v : V) : Finset ℕ :=
  X.filter (fun x => reaches A v (p x))

def trees (N : Graph) (A : Finset Arc) (X : Finset ℕ) (p : ℕ → V) : Row :=
  (N.vertices.image (beneath A X p)).filter (fun C => 2 ≤ C.card ∧ C ≠ X)

def HasRow (G : Graph) (X : Finset ℕ) (p : ℕ → V) (t : Row) : Prop :=
  ∃ A, switching G A ∧ t ⊆ trees G A X p

def searchNodes (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1+R*searchNodes R d

section Coverage
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Covered (choices : α → Finset β) (W : Finset β) (r : α) : Prop :=
  ∃ x ∈ choices r, x ∈ W
end Coverage

/-- The core leaf has label `none`, and each potential donor has label `some i`. Each
row prescribes its core-donor cherry and attaches all other leaves to the root. -/
def starSiblings {m : ℕ} (row : Fin m) : Option (Fin m) → Finset (Option (Fin m))
  | none => {some row}
  | some j => if j = row then {none} else
      ((Finset.univ.erase j).erase row).image some

def StarCover {m : ℕ} (pick : Option (Fin m)) (D : Finset (Option (Fin m))) : Prop :=
  ∀ row : Fin m, Covered (fun i => starSiblings i pick) D row

def allSwitchings (N : Graph) : Finset (Finset Arc) := by
  classical
  exact N.arcs.powerset.filter (switching N)

def switchingRows (N : Graph) (X : Finset ℕ) : Row → Prop :=
  fun row => row ∈ (allSwitchings N).image (fun A => clades N A X)

def rim (q : ℕ → V) (D : Finset ℕ) (x : ℕ) (r : V) :=
  insert r (insert (q x) (D.image q))

structure Fringe (m : Bool) (G H : Graph) (X : Finset ℕ) (q p : ℕ → V)
    (x : ℕ) (D : Finset ℕ) (r : V) : Prop where
  top : Base G
  stem : Base H
  root : G.root = H.root
  cut : G.vertices = H.vertices ∪ rim q D x r
  clear : Disjoint H.vertices (rim q D x r)
  live : x ∈ X
  inside : D ⊆ X.erase x
  donors : D.Nonempty
  cap : m = true → D.card ≤ 2
  sign : r = q x ↔ D.card = 1
  extra : r ≠ q x → r ∉ X.image q
  leaf : Set.InjOn q X
  tag : Set.InjOn p (X.erase x)
  rest : ∀ i ∈ X.erase x, i ∉ D → q i = p i
  slot : ∀ i ∈ X.erase x, p i ∈ H.vertices
  old : ∀ v ∈ H.vertices, pre G.arcs v = pre H.arcs v
  origin : ∀ d ∈ D, post H.arcs (p d) = ∅
  shoots : ∀ d ∈ D, pre G.arcs (q d) = {p d}
  branch : pre G.arcs r = D.image p
  last : r ≠ q x → pre G.arcs (q x) = {r}

def pointGraph (v : V) : Graph := ⟨{v},∅,v⟩

abbrev Attempt := ℕ × Finset ℕ
abbrev Plan := List Attempt

inductive Executes (m : Bool) : Profile → ℕ → Plan → Prop where
  | done {P : Profile} {k : ℕ} (one : P.taxa.card = 1) : Executes m P k []
  | pick {P : Profile} {x j k : ℕ} {D : Finset ℕ} {s : Plan}
      (take : Move m P x D) (tail : Executes m (restrict P x) j s)
      (budget : j + (D.card - 1) ≤ k) : Executes m P k ((x,D)::s)

inductive Assembly (m : Bool) : Finset ℕ → (ℕ → V) → Plan → Graph → Prop where
  | single (i : ℕ) (q : ℕ → V) : Assembly m {i} q [] (pointGraph (q i))
  | extend {G H : Graph} {X : Finset ℕ} {q p : ℕ → V}
      {x : ℕ} {D : Finset ℕ} {r : V} {s : Plan}
      (fringe : Fringe m G H X q p x D r) (tail : Assembly m (X.erase x) p s H) :
      Assembly m X q ((x,D)::s) G

def Written (m : Bool) (X : Finset ℕ) (s : Plan) (G : Graph) :=
  Assembly m X Sum.inl s G ∧ ∀ i, Sum.inl i ∈ G.vertices → i ∈ X

end TemporalRefinement
