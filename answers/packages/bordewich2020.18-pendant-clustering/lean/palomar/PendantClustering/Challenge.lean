module
public import Mathlib
@[expose] public section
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

/-- Pendant edges indexed by the taxa they isolate. -/
def singletonCuts (D : Taxa) : Hierarchy := D.image (fun x => {x})

def combTwoTriples : Hierarchy := {{0,1,2}, {3,4,5}, {6,7,8}}

def combTwoCuts : Hierarchy := {{1}, {3}, {6}}

end PendantClustering
-- END SHARED DEFINITIONS

namespace PendantClusteringChallenge
open PendantClustering Finset
open scoped Classical BigOperators

theorem exposure_witness (X : Taxa) (H J : Hierarchy) (A B : Taxa)
    (_h : Models X H) (_j : Models X J) (_a : A ∈ H \ J) (b : B ∈ J)
    (ab : A ⊆ B) (least : ∀ C ∈ J, A ⊆ C → B ⊆ C) :
    B.card = A.card + 1 ↔ ∃ x ∉ A, insert x A ∈ J := by
  sorry

theorem cut_hits_hull (X : Taxa) (H J E F : Hierarchy) (Q : Taxa)
    (h : badTriple X H J Q) (af : agreement X H J E F) : (E ∩ hull H Q).Nonempty := by
  sorry

theorem packing_le_hits (X : Taxa) (H J P V : Hierarchy)
    (p : packing X H J P) (hv : hits X H J V) : P.card ≤ V.card := by
  sorry

theorem packing_bound (X : Taxa) (H J P E F : Hierarchy) (_h : Models X H) (_j : Models X J)
    (p : packing X H J P) (af : agreement X H J E F) : P.card ≤ E.card := by
  sorry

theorem capacity_exclusion (X : Taxa) (H J P : Hierarchy) (C : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (p : packing X H J P)
    (tooMany : 1 + (slots X H J C).card * ell < P.card) :
    ¬∃ E F : Hierarchy, agreement X H J E F ∧
      ∃ cuts : Taxa → Hierarchy, (∀ Q ∈ slots X H J C, (cuts Q).card ≤ ell) ∧
        E ⊆ insert C ((slots X H J C).biUnion cuts) := by
  sorry

theorem packing_duality (X : Taxa) (H J : Hierarchy) (h : Models X H) (_j : Models X J) :
    ∃ P V, packing X H J P ∧ hits X H J V ∧ P.card = V.card := by
  sorry

theorem independent_minima (X : Taxa) (H J : Hierarchy) (G : Taxa) (ell : ℕ)
    (h : Models X H) (_j : Models X J) (D : Taxa → Taxa) (fit : fits X H J G D ell)
    (minimal : ∀ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)),
      ∀ S, localOK (restrictCl H (X \ G)) (restrictCl J (X \ G)) C S ell → (D C).card ≤ S.card) :
    ∀ D', fits X H J G D' ell → (totalDeleted X H J G D).card ≤ (totalDeleted X H J G D').card := by
  sorry

theorem matched_graft_of_backbones (X C D : Taxa) (H J : Hierarchy)
    (h : Models X H) (j : Models X J) (hcH : C ∈ H) (hcJ : C ∈ J)
    (hcX : C ⊂ X) (hd : D ⊆ X)
    (hi : (C \ D).Nonempty) (ho : ((X \ C) \ D).Nonempty)
    (agreeI : restrictCl H (C \ D) = restrictCl J (C \ D))
    (agreeO : restrictCl H ((X \ C) \ D) = restrictCl J ((X \ C) \ D)) :
    let E := insert C (singletonCuts D)
    agreement X H J E E ∧ acyclic H J (forest X E) := by
  sorry

theorem comb_two_packing :
    packing (comb 2).1.labels (comb 2).1.clades (comb 2).2.clades combTwoTriples ∧
    combTwoTriples.card = 3 := by
  sorry

theorem comb_two_optimum :
    let X := (comb 2).1.labels
    let H := (comb 2).1.clades
    let J := (comb 2).2.clades
    (groups H J = {X}) ∧ combTwoCuts.card = 3 ∧
    agreement X H J combTwoCuts combTwoCuts ∧ acyclic H J (forest X combTwoCuts) ∧
    ∀ E F, agreement X H J E F → 3 ≤ E.card := by
  sorry

end PendantClusteringChallenge
