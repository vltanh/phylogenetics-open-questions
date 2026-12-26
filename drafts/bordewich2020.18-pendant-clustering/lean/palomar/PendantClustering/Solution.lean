module
public import PendantClustering.Results
public section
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
  exact PendantClustering.graft X H J G D ell h j fit

/-- Theorem 1, fixed global choices admit additive local optima. -/
theorem independent_minima (X : Taxa) (H J : Hierarchy) (G : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (D : Taxa → Taxa) (fit : fits X H J G D ell)
    (minimal : ∀ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)),
      ∀ S, localOK (restrictCl H (X \ G)) (restrictCl J (X \ G)) C S ell → (D C).card ≤ S.card) :
    ∀ D', fits X H J G D' ell → (totalDeleted X H J G D).card ≤ (totalDeleted X H J G D').card := by
  exact PendantClustering.independent_minima X H J G ell h j D fit minimal

/-- Theorem 3, optimal conflict packing and equal vertex transversal. -/
theorem packing_duality (X : Taxa) (H J : Hierarchy) (h : Models X H) (j : Models X J) :
    ∃ P V, packing X H J P ∧ hits X H J V ∧ P.card = V.card := by
  exact PendantClustering.packing_duality X H J h j

/-- Theorem 3, unrestricted agreement-forest cut lower bound. -/
theorem packing_bound (X : Taxa) (H J P E F : Hierarchy) (h : Models X H) (j : Models X J)
    (p : packing X H J P) (af : agreement X H J E F) : P.card ≤ E.card := by
  exact PendantClustering.packing_bound X H J P E F h j p af

/-- Theorem 2, least containing clade recognizes a one-label exposure. -/
theorem exposure_witness (X : Taxa) (H J : Hierarchy) (A B : Taxa)
    (h : Models X H) (j : Models X J) (a : A ∈ H \ J) (b : B ∈ J)
    (ab : A ⊆ B) (least : ∀ C ∈ J, A ⊆ C → B ⊆ C) :
    B.card = A.card + 1 ↔ ∃ x ∉ A, insert x A ∈ J := by
  exact PendantClustering.exposure_witness X H J A B h j a b ab least

/-- Theorem 2, exact one-label common-cluster count. -/
theorem deletion_sensitivity (X : Taxa) (H J : Hierarchy) (x : ℕ)
    (h : Models X H) (j : Models X J) (hx : x ∈ X) :
    (groups (restrictCl H (X.erase x)) (restrictCl J (X.erase x))).card +
      cherryLoss H J x + mergeLoss H J x =
      (groups H J).card + fresh H J x + fresh J H x := by
  exact PendantClustering.deletion_sensitivity X H J x h j hx

/-- Theorem 2, exact two-component count for a matched edge. -/
theorem matched_sensitivity (X : Taxa) (H J : Hierarchy) (P C : Taxa)
    (h : Models X H) (j : Models X J) (p : P ∈ groups H J) (c : C ∈ atoms (common H J) P) :
    (slots X H J C).card + 1 = (groups H J).card + residualQuotientCount H J P C := by
  exact PendantClustering.matched_sensitivity X H J P C h j p c

/-- Theorem 1, acyclic gluing across a matched edge. -/
theorem matched_graft (X : Taxa) (H J : Hierarchy) (C : Taxa) (D D' : Taxa → Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (c : C ∈ (common H J).erase X)
    (inside : fits C (restrictCl H C) (restrictCl J C) ∅ D ell)
    (outside : fits (X \ C) (restrictCl H (X \ C)) (restrictCl J (X \ C)) ∅ D' ell) :
    let I := totalDeleted C (restrictCl H C) (restrictCl J C) ∅ D
    let O := totalDeleted (X \ C) (restrictCl H (X \ C)) (restrictCl J (X \ C)) ∅ D'
    let E := insert C ((I ∪ O).image (fun x => ({x} : Taxa)))
    agreement X H J E E ∧ acyclic H J (forest X E) := by
  exact PendantClustering.matched_graft X H J C D D' ell h j c inside outside

/-- Corollary to Theorem 3, arbitrary local-cut capacity obstruction. -/
theorem capacity_exclusion (X : Taxa) (H J P : Hierarchy) (C : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (p : packing X H J P)
    (tooMany : 1 + (slots X H J C).card * ell < P.card) :
    ¬∃ E F : Hierarchy, agreement X H J E F ∧
      ∃ cuts : Taxa → Hierarchy, (∀ Q ∈ slots X H J C, (cuts Q).card ≤ ell) ∧
        E ⊆ insert C ((slots X H J C).biUnion cuts) := by
  exact PendantClustering.capacity_exclusion X H J P C ell h j p tooMany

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
  exact PendantClustering.comb_optimum m hm

end PendantClusteringChallenge
