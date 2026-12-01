module
public import Mathlib
public section
-- BEGIN SHARED DEFINITIONS
namespace PendantClustering
open Finset
open scoped Classical

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree

abbrev Taxa := Finset ℕ
abbrev Hierarchy := Finset Taxa

def Tree.labels : Tree → Taxa
  | .leaf x => {x}
  | .fork a b => a.labels ∪ b.labels

def Tree.valid : Tree → Prop
  | .leaf _ => True
  | .fork a b => a.valid ∧ b.valid ∧ Disjoint a.labels b.labels

def Tree.clades : Tree → Hierarchy
  | .leaf x => {{x}}
  | .fork a b => insert (a.labels ∪ b.labels) (a.clades ∪ b.clades)

def Models (X : Taxa) (H : Hierarchy) : Prop :=
  ∃ t : Tree, t.valid ∧ t.labels = X ∧ t.clades = H

def restrictCl {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (Y : Finset α) :=
  (H.image (fun C => C ∩ Y)).erase ∅

def common (H J : Hierarchy) := H ∩ J

def atoms (K : Hierarchy) (C : Taxa) : Hierarchy :=
  K.filter (fun A => A ⊂ C ∧ ∀ B ∈ K, A ⊂ B → ¬B ⊂ C)

def quotient (H K : Hierarchy) (C : Taxa) : Finset Hierarchy :=
  ((H.filter (fun B => B ⊆ C)).image (fun B => (atoms K C).filter (fun A => A ⊆ B))).erase ∅

def groups (H J : Hierarchy) := (common H J).filter (fun C => 2 ≤ C.card)

def localOK (H J : Hierarchy) (C D : Taxa) (ell : ℕ) : Prop :=
  let K := common H J
  let keep := (atoms K C).filter (fun A => A.card > 1 ∨ ¬A ⊆ D)
  D.card ≤ ell ∧ (∀ x ∈ D, {x} ∈ atoms K C) ∧ keep.Nonempty ∧
    restrictCl (quotient H K C) keep = restrictCl (quotient J K C) keep

/-- A global set and choices of pendant local cuts, one per common-cluster quotient. -/
def fits (X : Taxa) (H J : Hierarchy) (G : Taxa) (D : Taxa → Taxa) (ell : ℕ) : Prop :=
  G ⊂ X ∧
  let A := restrictCl H (X \ G)
  let B := restrictCl J (X \ G)
  ∀ C ∈ groups A B, localOK A B C (D C) ell

def totalDeleted (X : Taxa) (H J : Hierarchy) (G : Taxa) (D : Taxa → Taxa) :=
  G ∪ (groups (restrictCl H (X \ G)) (restrictCl J (X \ G))).biUnion D

/-- A tree edge is identified with the taxon clade at its lower endpoint. -/
def pieceAt (X : Taxa) (edges : Hierarchy) (x : ℕ) : Taxa :=
  X.filter (fun y => ∀ E ∈ edges, x ∈ E ↔ y ∈ E)

def forest (X : Taxa) (edges : Hierarchy) := X.image (pieceAt X edges)

def agreement (X : Taxa) (H J E F : Hierarchy) : Prop :=
  E ⊆ H.erase X ∧ F ⊆ J.erase X ∧ forest X E = forest X F ∧
    ∀ A ∈ forest X E, restrictCl H A = restrictCl J A

def above (H : Hierarchy) (A B : Taxa) : Prop :=
  (∀ C ∈ H, A ⊆ C → B ⊆ C) ∧ (∃ C ∈ H, B ⊆ C ∧ ¬A ⊆ C)

def acyclic (H J parts : Hierarchy) : Prop :=
  ∃ rank : Taxa → ℕ, ∀ A ∈ parts, ∀ B ∈ parts,
    above H A B ∨ above J A B → rank A < rank B

def badTriple (X : Taxa) (H J : Hierarchy) (Q : Taxa) : Prop :=
  Q ⊆ X ∧ Q.card = 3 ∧ restrictCl H Q ≠ restrictCl J Q

/-- Vertex clades in the minimal connected subtree spanning Q. -/
def hull (H : Hierarchy) (Q : Taxa) : Hierarchy :=
  H.filter (fun C => (C ∩ Q).Nonempty ∧
    (¬Q ⊆ C ∨ ∀ B ∈ H, Q ⊆ B → C ⊆ B))

def packing (X : Taxa) (H J P : Hierarchy) : Prop :=
  (∀ Q ∈ P, badTriple X H J Q) ∧
    ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint (hull H Q) (hull H R)

def hits (X : Taxa) (H J V : Hierarchy) : Prop :=
  V ⊆ H ∧ ∀ Q, badTriple X H J Q → (V ∩ hull H Q).Nonempty

def fresh (H J : Hierarchy) (x : ℕ) : ℕ :=
  ((H \ J).filter (fun A => 2 ≤ A.card ∧ x ∉ A ∧ insert x A ∈ J \ H)).card

def cherryLoss (H J : Hierarchy) (x : ℕ) : ℕ :=
  ((common H J).filter (fun A => A.card = 2 ∧ x ∈ A)).card

def mergeLoss (H J : Hierarchy) (x : ℕ) : ℕ :=
  ((common H J).filter (fun A => 2 ≤ A.card ∧ x ∉ A ∧ insert x A ∈ common H J)).card

def slots (X : Taxa) (H J : Hierarchy) (C : Taxa) : Hierarchy :=
  groups (restrictCl H C) (restrictCl J C) ∪
  groups (restrictCl H (X \ C)) (restrictCl J (X \ C))

def residualQuotientCount (H J : Hierarchy) (P C : Taxa) : ℕ :=
  let K := common H J
  let Y := (atoms K P).erase C
  let A := restrictCl (quotient H K P) Y
  let B := restrictCl (quotient J K P) Y
  ((A ∩ B).filter (fun D => 2 ≤ D.card)).card

def W (r x : ℕ) : Tree := .fork (.leaf r) (.leaf x)

def combPair : ℕ → Tree × Tree
  | 0 => (.fork (W 0 1) (.leaf 2), W 0 2)
  | j+1 =>
    let (s,t) := combPair j
    let a := 3+3*j
    let add := fun (v : Tree) (x : ℕ) => Tree.fork v (.leaf x)
    (add (add (add s a) (a+1)) (a+2), add (add (add t (a+1)) (a+2)) a)

def comb (m : ℕ) : Tree × Tree :=
  let (s,t) := combPair m
  (s, .fork t (.leaf 1))

end PendantClustering
-- END SHARED DEFINITIONS

namespace PendantClusteringChallenge
open Finset
open scoped Classical
open PendantClustering

/-- Theorem 1, gluing local pendant solutions. -/
theorem graft (X : Taxa) (H J : Hierarchy) (G : Taxa) (D : Taxa → Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (fit : fits X H J G D ell) :
    let deleted := totalDeleted X H J G D
    let E := deleted.image (fun x => ({x} : Taxa))
    (X \ deleted).Nonempty ∧ agreement X H J E E ∧ acyclic H J (forest X E) := by
  sorry

/-- Theorem 1, fixed global choices admit additive local optima. -/
theorem independent_minima (X : Taxa) (H J : Hierarchy) (G : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (D : Taxa → Taxa) (fit : fits X H J G D ell)
    (minimal : ∀ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)),
      ∀ S, localOK (restrictCl H (X \ G)) (restrictCl J (X \ G)) C S ell → (D C).card ≤ S.card) :
    ∀ D', fits X H J G D' ell → (totalDeleted X H J G D).card ≤ (totalDeleted X H J G D').card := by
  sorry

/-- Theorem 3, optimal conflict packing and equal vertex transversal. -/
theorem packing_duality (X : Taxa) (H J : Hierarchy) (h : Models X H) (j : Models X J) :
    ∃ P V, packing X H J P ∧ hits X H J V ∧ P.card = V.card := by
  sorry

/-- Theorem 3, unrestricted agreement-forest cut lower bound. -/
theorem packing_bound (X : Taxa) (H J P E F : Hierarchy) (h : Models X H) (j : Models X J)
    (p : packing X H J P) (af : agreement X H J E F) : P.card ≤ E.card := by
  sorry

/-- Theorem 2, least containing clade recognizes a one-label exposure. -/
theorem exposure_witness (X : Taxa) (H J : Hierarchy) (A B : Taxa)
    (h : Models X H) (j : Models X J) (a : A ∈ H \ J) (b : B ∈ J)
    (ab : A ⊆ B) (least : ∀ C ∈ J, A ⊆ C → B ⊆ C) :
    B.card = A.card + 1 ↔ ∃ x ∉ A, insert x A ∈ J := by
  sorry

/-- Theorem 2, exact one-label common-cluster count. -/
theorem deletion_sensitivity (X : Taxa) (H J : Hierarchy) (x : ℕ)
    (h : Models X H) (j : Models X J) (hx : x ∈ X) :
    (groups (restrictCl H (X.erase x)) (restrictCl J (X.erase x))).card +
      cherryLoss H J x + mergeLoss H J x =
      (groups H J).card + fresh H J x + fresh J H x := by
  sorry

/-- Theorem 2, exact two-component count for a matched edge. -/
theorem matched_sensitivity (X : Taxa) (H J : Hierarchy) (P C : Taxa)
    (h : Models X H) (j : Models X J) (p : P ∈ groups H J) (c : C ∈ atoms (common H J) P) :
    (slots X H J C).card + 1 = (groups H J).card + residualQuotientCount H J P C := by
  sorry

/-- Theorem 1, acyclic gluing across a matched edge. -/
theorem matched_graft (X : Taxa) (H J : Hierarchy) (C : Taxa) (D D' : Taxa → Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (c : C ∈ (common H J).erase X)
    (inside : fits C (restrictCl H C) (restrictCl J C) ∅ D ell)
    (outside : fits (X \ C) (restrictCl H (X \ C)) (restrictCl J (X \ C)) ∅ D' ell) :
    let I := totalDeleted C (restrictCl H C) (restrictCl J C) ∅ D
    let O := totalDeleted (X \ C) (restrictCl H (X \ C)) (restrictCl J (X \ C)) ∅ D'
    let E := insert C ((I ∪ O).image (fun x => ({x} : Taxa)))
    agreement X H J E E ∧ acyclic H J (forest X E) := by
  sorry

/-- Corollary to Theorem 3, arbitrary local-cut capacity obstruction. -/
theorem capacity_exclusion (X : Taxa) (H J P : Hierarchy) (C : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (p : packing X H J P)
    (tooMany : 1 + (slots X H J C).card * ell < P.card) :
    ¬∃ E F : Hierarchy, agreement X H J E F ∧
      ∃ cuts : Taxa → Hierarchy, (∀ Q ∈ slots X H J C, (cuts Q).card ≤ ell) ∧
        E ⊆ insert C ((slots X H J C).biUnion cuts) := by
  sorry

/-- Theorem 4, unbounded optimum for a one-global one-local family. -/
theorem comb_optimum (m : ℕ) (hm : 1 ≤ m) :
    let (s,t) := comb m
    let X := s.labels
    let H := s.clades
    let J := t.clades
    (groups H J = {X}) ∧
    (∃ D, fits X H J {1} D 1 ∧ (totalDeleted X H J {1} D).card = m+1) ∧
    (∃ P, packing X H J P ∧ P.card = m+1) ∧
    (∀ E F, agreement X H J E F → m+1 ≤ E.card) := by
  sorry

end PendantClusteringChallenge
