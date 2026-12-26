import ScoreDistribution

namespace ScoreDistributionChallenge
open ScoreDistribution
open scoped BigOperators

theorem geneProfile_valid (genes : List Tree) : ValidProfile (geneProfile genes) := by
  exact ScoreDistribution.geneProfile_valid genes

theorem geneProfile_present (genes : List Tree) (C : Finset ℕ)
    (h : ∀ g ∈ genes, leaves g ⊆ C) : Present (geneProfile genes) C := by
  exact ScoreDistribution.geneProfile_present genes C h

theorem lca_depth (t : Tree) (ht : WellFormed t) (U : Finset ℕ)
    (hne : U.Nonempty) (hU : U ⊆ leaves t) :
    ((lca t U).length : ℤ) =
      ((properClusters t).map fun C => bit (U ⊆ C)).sum := by
  exact ScoreDistribution.lca_depth t ht U hne hU

theorem specs_lca (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    specs t p = 1 - lcaDup t p := by
  exact ScoreDistribution.specs_lca t ht p hp hin

theorem duplication_bridge (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    dupSigned t p = lcaDup t p := by
  exact ScoreDistribution.duplication_bridge t ht p hp hin

theorem loss_bridge (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    lossSigned t p = lcaLoss t p := by
  exact ScoreDistribution.loss_bridge t ht p hp hin

theorem local_pair_nonneg (A B : Finset ℕ) (hd : Disjoint A B)
    (p : GeneFork) (hp : ValidFork p) : 0 ≤ rootDup A B p ∧ 0 ≤ rootLoss A B p := by
  exact ScoreDistribution.local_pair_nonneg A B hd p hp

theorem score_lca (t : Tree) (ht : WellFormed t) (F : Profile)
    (hF : ValidProfile F) (hin : Present F (leaves t)) :
    ((score F t).1 : ℤ) = (F.map (lcaDup t)).sum ∧
    ((score F t).2 : ℤ) = (F.map (lcaLoss t)).sum := by
  exact ScoreDistribution.score_lca t ht F hF hin

theorem canonical_height_lt (t : Tree) (ht : Canonical t) : height t < (leaves t).card := by
  exact ScoreDistribution.canonical_height_lt t ht

theorem all_species_trees (C : Finset ℕ) (t : Tree) :
    t ∈ trees C.card C ↔ Canonical t ∧ leaves t = C := by
  exact ScoreDistribution.all_species_trees C t

theorem inside_eq_sum {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (k : ℕ) (C : Finset ℕ) :
    inside tip join k C = ∑ t ∈ trees k C, treeWeight tip join t := by
  exact ScoreDistribution.inside_eq_sum tip join k C

theorem subset_recurrence {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (C : Finset ℕ) (hC : C.Nonempty)
    (hsize : C.card ≠ 1) :
    inside tip join C.card C =
      ∑ A ∈ splits C, join A (C \ A) * inside tip join A.card A *
        inside tip join (C \ A).card (C \ A) := by
  exact ScoreDistribution.subset_recurrence tip join C hC hsize

theorem weight_monomial {R : Type*} [CommSemiring R] (F : Profile) (x y : R) (t : Tree) :
    treeWeight (tipWeight F x) (joinWeight F x y) t = x ^ (score F t).1 * y ^ (score F t).2 := by
  exact ScoreDistribution.weight_monomial F x y t

theorem forest_distribution {R : Type*} [CommSemiring R] (genes : List Tree)
    (C : Finset ℕ) (h : ∀ g ∈ genes, leaves g ⊆ C) (x y : R) :
    inside (tipWeight (geneProfile genes) x) (joinWeight (geneProfile genes) x y) C.card C =
      ∑ t ∈ trees C.card C,
        x ^ (((geneProfile genes).map (lcaDup t)).sum).toNat *
        y ^ (((geneProfile genes).map (lcaLoss t)).sum).toNat := by
  exact ScoreDistribution.forest_distribution genes C h x y

end ScoreDistributionChallenge
