module
public import PendantClustering.Defs
public section
namespace PendantClustering
open Finset
open scoped Classical

theorem graft (X : Taxa) (H J : Hierarchy) (G : Taxa) (D : Taxa → Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (fit : fits X H J G D ell) :
    let deleted := totalDeleted X H J G D
    let E := deleted.image (fun x => ({x} : Taxa))
    (X \ deleted).Nonempty ∧ agreement X H J E E ∧ acyclic H J (forest X E) := by
  sorry

theorem independent_minima (X : Taxa) (H J : Hierarchy) (G : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (D : Taxa → Taxa) (fit : fits X H J G D ell)
    (minimal : ∀ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)),
      ∀ S, localOK (restrictCl H (X \ G)) (restrictCl J (X \ G)) C S ell → (D C).card ≤ S.card) :
    ∀ D', fits X H J G D' ell → (totalDeleted X H J G D).card ≤ (totalDeleted X H J G D').card := by
  sorry

theorem packing_duality (X : Taxa) (H J : Hierarchy) (h : Models X H) (j : Models X J) :
    ∃ P V, packing X H J P ∧ hits X H J V ∧ P.card = V.card := by
  sorry

theorem packing_bound (X : Taxa) (H J P E F : Hierarchy) (h : Models X H) (j : Models X J)
    (p : packing X H J P) (af : agreement X H J E F) : P.card ≤ E.card := by
  sorry

theorem exposure_witness (X : Taxa) (H J : Hierarchy) (A B : Taxa)
    (h : Models X H) (j : Models X J) (a : A ∈ H \ J) (b : B ∈ J)
    (ab : A ⊆ B) (least : ∀ C ∈ J, A ⊆ C → B ⊆ C) :
    B.card = A.card + 1 ↔ ∃ x ∉ A, insert x A ∈ J := by
  sorry

theorem deletion_sensitivity (X : Taxa) (H J : Hierarchy) (x : ℕ)
    (h : Models X H) (j : Models X J) (hx : x ∈ X) :
    (groups (restrictCl H (X.erase x)) (restrictCl J (X.erase x))).card +
      cherryLoss H J x + mergeLoss H J x =
      (groups H J).card + fresh H J x + fresh J H x := by
  sorry

theorem matched_sensitivity (X : Taxa) (H J : Hierarchy) (P C : Taxa)
    (h : Models X H) (j : Models X J) (p : P ∈ groups H J) (c : C ∈ atoms (common H J) P) :
    (slots X H J C).card + 1 = (groups H J).card + residualQuotientCount H J P C := by
  sorry

theorem matched_graft (X : Taxa) (H J : Hierarchy) (C : Taxa) (D D' : Taxa → Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (c : C ∈ (common H J).erase X)
    (inside : fits C (restrictCl H C) (restrictCl J C) ∅ D ell)
    (outside : fits (X \ C) (restrictCl H (X \ C)) (restrictCl J (X \ C)) ∅ D' ell) :
    let I := totalDeleted C (restrictCl H C) (restrictCl J C) ∅ D
    let O := totalDeleted (X \ C) (restrictCl H (X \ C)) (restrictCl J (X \ C)) ∅ D'
    let E := insert C ((I ∪ O).image (fun x => ({x} : Taxa)))
    agreement X H J E E ∧ acyclic H J (forest X E) := by
  sorry

/-- The allocation of remaining cut edges is a necessary certificate for local budget ell. -/
theorem capacity_exclusion (X : Taxa) (H J P : Hierarchy) (C : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (p : packing X H J P)
    (tooMany : 1 + (slots X H J C).card * ell < P.card) :
    ¬∃ E F : Hierarchy, agreement X H J E F ∧
      ∃ cuts : Taxa → Hierarchy, (∀ Q ∈ slots X H J C, (cuts Q).card ≤ ell) ∧
        E ⊆ insert C ((slots X H J C).biUnion cuts) := by
  sorry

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

end PendantClustering
