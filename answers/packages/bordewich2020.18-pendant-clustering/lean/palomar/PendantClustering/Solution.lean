module

public import PendantClustering.Results

@[expose] public section

namespace PendantClusteringChallenge
open PendantClustering Finset
open scoped Classical BigOperators

theorem exposure_witness (X : Taxa) (H J : Hierarchy) (A B : Taxa)
    (_h : Models X H) (_j : Models X J) (_a : A ∈ H \ J) (b : B ∈ J)
    (ab : A ⊆ B) (least : ∀ C ∈ J, A ⊆ C → B ⊆ C) :
    B.card = A.card + 1 ↔ ∃ x ∉ A, insert x A ∈ J :=
  PendantClustering.exposure_witness X H J A B _h _j _a b ab least

theorem cut_hits_hull (X : Taxa) (H J E F : Hierarchy) (Q : Taxa)
    (h : badTriple X H J Q) (af : agreement X H J E F) : (E ∩ hull H Q).Nonempty :=
  PendantClustering.cut_hits_hull X H J E F Q h af

theorem packing_le_hits (X : Taxa) (H J P V : Hierarchy)
    (p : packing X H J P) (hv : hits X H J V) : P.card ≤ V.card :=
  PendantClustering.packing_le_hits X H J P V p hv

theorem packing_bound (X : Taxa) (H J P E F : Hierarchy) (_h : Models X H) (_j : Models X J)
    (p : packing X H J P) (af : agreement X H J E F) : P.card ≤ E.card :=
  PendantClustering.packing_bound X H J P E F _h _j p af

theorem capacity_exclusion (X : Taxa) (H J P : Hierarchy) (C : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (p : packing X H J P)
    (tooMany : 1 + (slots X H J C).card * ell < P.card) :
    ¬∃ E F : Hierarchy, agreement X H J E F ∧
      ∃ cuts : Taxa → Hierarchy, (∀ Q ∈ slots X H J C, (cuts Q).card ≤ ell) ∧
        E ⊆ insert C ((slots X H J C).biUnion cuts) :=
  PendantClustering.capacity_exclusion X H J P C ell h j p tooMany

theorem packing_duality (X : Taxa) (H J : Hierarchy) (h : Models X H) (_j : Models X J) :
    ∃ P V, packing X H J P ∧ hits X H J V ∧ P.card = V.card :=
  PendantClustering.packing_duality X H J h _j

theorem independent_minima (X : Taxa) (H J : Hierarchy) (G : Taxa) (ell : ℕ)
    (h : Models X H) (_j : Models X J) (D : Taxa → Taxa) (fit : fits X H J G D ell)
    (minimal : ∀ C ∈ groups (restrictCl H (X \ G)) (restrictCl J (X \ G)),
      ∀ S, localOK (restrictCl H (X \ G)) (restrictCl J (X \ G)) C S ell → (D C).card ≤ S.card) :
    ∀ D', fits X H J G D' ell → (totalDeleted X H J G D).card ≤ (totalDeleted X H J G D').card :=
  PendantClustering.independent_minima X H J G ell h _j D fit minimal

theorem matched_graft_of_backbones (X C D : Taxa) (H J : Hierarchy)
    (h : Models X H) (j : Models X J) (hcH : C ∈ H) (hcJ : C ∈ J)
    (hcX : C ⊂ X) (hd : D ⊆ X)
    (hi : (C \ D).Nonempty) (ho : ((X \ C) \ D).Nonempty)
    (agreeI : restrictCl H (C \ D) = restrictCl J (C \ D))
    (agreeO : restrictCl H ((X \ C) \ D) = restrictCl J ((X \ C) \ D)) :
    let E := insert C (singletonCuts D)
    agreement X H J E E ∧ acyclic H J (forest X E) :=
  PendantClustering.matched_graft_of_backbones X C D H J h j hcH hcJ hcX hd hi ho agreeI agreeO

theorem comb_two_packing :
    packing (comb 2).1.labels (comb 2).1.clades (comb 2).2.clades combTwoTriples ∧
    combTwoTriples.card = 3 :=
  PendantClustering.comb_two_packing

theorem comb_two_optimum :
    let X := (comb 2).1.labels
    let H := (comb 2).1.clades
    let J := (comb 2).2.clades
    (groups H J = {X}) ∧ combTwoCuts.card = 3 ∧
    agreement X H J combTwoCuts combTwoCuts ∧ acyclic H J (forest X combTwoCuts) ∧
    ∀ E F, agreement X H J E F → 3 ≤ E.card :=
  PendantClustering.comb_two_optimum

end PendantClusteringChallenge
