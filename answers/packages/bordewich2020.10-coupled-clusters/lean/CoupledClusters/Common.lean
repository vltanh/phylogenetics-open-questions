module

public import CoupledClusters.Defs

set_option autoImplicit false

@[expose] public noncomputable section

namespace CoupledClusters

open Finset
open scoped Classical

def copiedVertices (q : ℕ) (verts : Finset V) : Finset V :=
  (range q).biUnion (fun j => verts.image (copyV j))

def copiedArcs (q : ℕ) (arcs : Finset Arc) : Finset Arc :=
  (range q).biUnion (fun j => arcs.image (fun e => (copyV j e.1, copyV j e.2)))

def switchedFamilies (N : Graph) (X : Finset ℕ) : Finset Row :=
  (N.arcs.powerset.filter (switching N)).image (fun A => clades N A X)

def labelOf (C : Finset ℕ) : V :=
  if h : ∃ x, C = {x} then .inl h.choose else .inr (Encodable.encode C)

def live (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Finset V :=
  N.vertices.filter (fun u => (desc A X u).Nonempty)

def project (A : Finset Arc) (X : Finset ℕ) (u : V) : V := labelOf (desc A X u)

def swept (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Graph where
  vertices := (live N A X).image (project A X)
  root := labelOf X
  arcs := (A.filter (fun (u,v) => (desc A X v).Nonempty ∧ desc A X v ⊂ desc A X u)).image
    (fun e => (project A X e.1, project A X e.2))

abbrev Family := Finset (Finset V)

def Nested (F : Family) : Prop := ∀ D ∈ F, ∀ E ∈ F, Disjoint D E ∨ D ⊆ E ∨ E ⊆ D

def Realizes (F : Family) (a b z : V) : Prop := ∃ D ∈ F, a ∈ D ∧ b ∈ D ∧ z ∉ D

structure Forked (S : Finset V) (F : Family) : Prop where
  root : S ∈ F
  parts : ∀ D ∈ F, D.Nonempty ∧ D ⊆ S
  tips : ∀ u ∈ S, {u} ∈ F
  nested : Nested F
  split : ∀ D ∈ F, 2 ≤ D.card →
    ∃ E ∈ F, ∃ G ∈ F, Disjoint E G ∧ E ∪ G = D

structure Layout (P : Profile) (K : Template) : Prop where
  donor : ∀ j, 0 < j → j ≤ K.rank → ∀ s, K.donor j s < j
  home : ∀ x ∈ P.taxa, K.home x ≤ K.rank

def mass (P : Profile) (K : Template) (t : Row) (c : ℕ) (D : Finset V) :=
  D.biUnion (block P K t c)

def LocalTrees (P : Profile) (K : Template) (F : ℕ → Family) : Prop :=
  (∀ c ≤ K.rank, Forked (symbols P K c) (F c)) ∧
  ∀ t ∈ maximalRows P, ∀ C ∈ t, ∃ c ≤ K.rank, ∃ D ∈ F c, mass P K t c D = C

structure Loose (N : Graph) (X : Finset ℕ) : Prop where
  ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices
  leaves : tips X ⊆ N.vertices
  only : ∀ x, Sum.inl x ∈ N.vertices → x ∈ X
  root : N.root ∈ N.vertices
  height : ∃ d : V → ℕ, ∀ e ∈ N.arcs, d e.1 < d e.2
  ins : ∀ v ∈ N.vertices, (pre N.arcs v).card ≤ 2 ∧
    ((pre N.arcs v).card = 0 ↔ v = N.root)
  outs : ∀ v ∈ N.vertices, (post N.arcs v).card ≤ 2 ∧
    ((post N.arcs v).card = 0 ↔ v ∈ tips X)
  merge : ∀ v ∈ N.vertices, (pre N.arcs v).card = 2 → (post N.arcs v).card = 1

def residual (P : Profile) := P.rows.filter fun t => ∀ u ∈ anchors P, ¬ t ⊆ u

def packed (P : Profile) : Profile :=
  ⟨P.taxa, insert ((residual P).biUnion id) (anchors P)⟩

def completed (P : Profile) (u : Row) : Profile := ⟨P.taxa,insert u P.rows⟩

def options (P : Profile) (t : Row) : Finset Row :=
  P.taxa.powerset.powerset.filter fun u =>
    t ⊆ u ∧ u.card = P.taxa.card - 2 ∧ good (completed P u)

def forces (P : Profile) (R : Finset Row) (k : ℕ) : Prop :=
  ∀ A : Finset Row, (∀ u ∈ A, u.card = P.taxa.card - 2 ∧ good (completed P u)) →
    (∀ t ∈ R, ∃ u ∈ A, t ⊆ u) → 2 ^ k - 1 ≤ A.card

def advance (R : Finset Row) (k r : ℕ) : ℕ → Profile → Prop
  | 0, P => 2 ^ k - 1 ≤ (anchors P).card ∧ (anchors P).card ≤ 2 ^ k ∧
      good (packed P) ∧ Feasible (packed P) r
  | n+1, P =>
    if 2 ^ k - 1 ≤ (anchors P).card then
      (anchors P).card ≤ 2 ^ k ∧ good (packed P) ∧ Feasible (packed P) r
    else ∃ t ∈ R, t ∈ residual P ∧ ∃ u ∈ options P t, advance R k r n (completed P u)

def incidence (P : Profile) (H : Host) : Finset Arc :=
  (coupled P).biUnion (fun t => t.image (fun C => (rowV H t, markV H C)))

def demand (P : Profile) (H : Host) (v : V) : Row :=
  (marks P).filter (fun C => v = markV H C ∨ (v, markV H C) ∈ incidence P H)

def decoded (P : Profile) (H : Host) : Profile :=
  ⟨P.taxa, insert ∅ ((hostVertices P H).image (demand P H))⟩

def indexed (select : Profile → ℕ → Host) : Prop :=
  ∀ P k, good P → SeparatelyFeasible P k →
    ValidHost P k (select P k) ∧ width P (select P k) ≤ 2^k*(k+2)-1+(coupled P).card

def wins (Q : Profile) (k : ℕ) (K : Template) : Prop :=
  K.rank ≤ k ∧ TemplateOK Q K

def searchAnswer (Q : Profile) (k : ℕ) (H : Host) (ans : Bool) (out : List Bool) : Prop :=
  if SeparatelyFeasible Q k then
    (ans = true ↔ ∃ K, wins (decoded Q H) k K) ∧
    (ans = true → ∃ K N, wins (decoded Q H) k K ∧
      (∀ J, wins (decoded Q H) k J → K.rank ≤ J.rank) ∧
      net N Q.taxa ∧ (∀ t ∈ (decoded Q H).rows, Displays N Q.taxa t) ∧
      rank N ≤ K.rank ∧ out = encodeNet N)
  else ans = false

def executes (M : Machine) (P : Profile) (k time : ℕ) (postcondition : Bool → List Bool → Prop) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    postcondition ans out

def HostRun (select : Profile → ℕ → Host) : Prop :=
  indexed select ∧ ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
    ∀ P k, good P → ∀ q, k ≤ q → (SeparatelyFeasible P k → k + width P (select P k) ≤ q) →
      executes M P k (f q * ((encode P k).length+1)^c) (searchAnswer P k (select P k))

def PackedRun : Prop :=
  ∃ (select : Profile → ℕ → Host) (M : Machine) (f : ℕ → ℕ) (c : ℕ),
    indexed select ∧ FiniteControl M ∧ Computable f ∧
    ∀ P k, good P → 2 ^ k - 1 ≤ (anchors P).card →
      executes M P k (f k * ((encode P k).length+1)^c)
        (if (anchors P).card ≤ 2 ^ k ∧ good (packed P) then
          searchAnswer (packed P) k (select (packed P) k) else fun ans _ => ans = false)

def answerSpec (P : Profile) (k : ℕ) (ans : Bool) (out : List Bool) : Prop :=
  (ans = true ↔ Feasible P k) ∧ (ans = true →
    ∃ N, net N P.taxa ∧ (∀ t ∈ P.rows, Displays N P.taxa t) ∧ rank N ≤ k ∧
      (∀ r, Feasible P r → rank N ≤ r) ∧ out = encodeNet N)

end CoupledClusters
