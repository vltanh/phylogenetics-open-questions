module

public import AstralRatio.Main

/-! Proofs of the independent Challenge targets. This file never imports the
    Challenge; the signatures and copied definitions are checked separately. -/

@[expose] public section

namespace AstralRatioChallenge

open AstralHierarchy AstralRatio
variable {k H m : ℕ}

theorem quartet_support_coverage (S : Finset (Taxon k H m)) (hS : S.card = 4) :
    ∃ q : Support k H (m+1), fourSet (quartetEmbedding q) = S := by
  exact AstralRatio.quartet_support_coverage S hS

theorem fourSet_embedding_injective :
    Function.Injective (fun q : Support k H (m+1) => fourSet (quartetEmbedding q)) := by
  exact AstralRatio.fourSet_embedding_injective

theorem actualCost_distance_sum (hk : 2 ≤ k) (t : Tree (Taxon k H m)) :
    actualCost t = ∑ i : Fin k, treeDistance (inputInstance k H m hk i) t := by
  exact AstralRatio.actualCost_distance_sum hk t

theorem central_instance_optimal (hk : 3 ≤ k) :
    IsPhylogenetic (centralInstance k H m (by omega)) ∧
    actualCost (centralInstance k H m (by omega)) = instanceOpt k H (m+1) ∧
    ∀ t : Tree (Taxon k H m), IsPhylogenetic t →
      instanceOpt k H (m+1) ≤ actualCost t := by
  exact AstralRatio.central_instance_optimal hk

theorem restricted_instance_optimum (hk : 3 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0) :
    UnionEligible (by omega) (inputInstance k H m (by omega) i₀) ∧
    actualCost (inputInstance k H m (by omega) i₀) =
      instanceOpt k H (m+1) + instanceGap k H (m+1) ∧
    ∀ t : Tree (Taxon k H m), UnionEligible (by omega) t →
      instanceOpt k H (m+1) + instanceGap k H (m+1) ≤ actualCost t := by
  exact AstralRatio.restricted_instance_optimum hk i₀ h₀

theorem central_instance_unique (hk : 4 ≤ k) (t : Tree (Taxon k H m))
    (ht : IsPhylogenetic t) (heq : actualCost t = instanceOpt k H (m+1)) :
    clusters t = clusters (centralInstance k H m (by omega)) := by
  exact AstralRatio.central_instance_unique hk t ht heq

theorem restricted_instance_unique (hk : 4 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0)
    (t : Tree (Taxon k H m)) (ht : UnionEligible (by omega) t)
    (heq : actualCost t = instanceOpt k H (m+1) + instanceGap k H (m+1)) :
    clusters t = clusters (inputInstance k H m (by omega) i₀) := by
  exact AstralRatio.restricted_instance_unique hk i₀ h₀ t ht heq

theorem medoid_bound {X : Type*} (d : X → X → ℚ) (k : ℕ) (hk : 0 < k)
    (p : Fin k → X) (center : X)
    (hself : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z) :
    ∃ i : Fin k, (k : ℚ) * (∑ j, d (p i) (p j)) ≤
      2 * ((k : ℚ) - 1) * (∑ i, d (p i) center) := by
  exact AstralRatio.medoid_bound d k hk p center hself hsymm htriangle

theorem two_input_median {X : Type*} (d : X → X → ℚ) (s t center : X)
    (hself : ∀ x, d x x=0) (hsymm : ∀ x y, d x y=d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y+d y z) :
    d s s+d t s=d s t ∧ d s t ≤ d s center+d t center := by
  exact AstralRatio.two_input_median d s t center hself hsymm htriangle

theorem two_input_positive_example :
    actualCost (inputInstance 2 0 0 (by decide) (0 : Fin 2))=1 := by
  exact AstralRatio.two_input_positive_example

theorem fixed_k_sharpness (k : ℕ) (hk : 3 ≤ k) (ε : ℚ) (hε : 0<ε) :
    ∃ H m : ℕ, ∃ i₀ : Fin k,
      i₀.val=0 ∧
      IsPhylogenetic (centralInstance k H m (by omega)) ∧
      UnionEligible (by omega) (inputInstance k H m (by omega) i₀) ∧
      0 < actualCost (centralInstance k H m (by omega)) ∧
      (∀ t : Tree (Taxon k H m), IsPhylogenetic t →
        actualCost (centralInstance k H m (by omega)) ≤ actualCost t) ∧
      (∀ t : Tree (Taxon k H m), UnionEligible (by omega) t →
        actualCost (inputInstance k H m (by omega) i₀) ≤ actualCost t) ∧
      sharpFactor k - ε <
        actualCost (inputInstance k H m (by omega) i₀) /
          actualCost (centralInstance k H m (by omega)) := by
  exact AstralRatio.fixed_k_sharpness k hk ε hε

theorem sharp_finite_gap (k t : ℕ) (hk : 3≤k) (ht : 1≤t) :
    0<sharpFactor k-ratio k t ∧
    sharpFactor k-ratio k t<((k : ℚ)-1)^2/((k : ℚ)*t) ∧
    ((k : ℚ)-1)^2/((k : ℚ)*t)<(k : ℚ)/t := by
  exact AstralRatio.sharp_finite_gap k t hk ht

theorem quadratic_actual_ratio (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (Taxon k (k^2) (k^2-1))=k+3*k^2 ∧
    (2 : ℚ)-3/k <
      actualCost (inputInstance k (k^2) (k^2-1) (by omega) ⟨0,by omega⟩) /
        actualCost (centralInstance k (k^2) (k^2-1) (by omega)) := by
  exact AstralRatio.quadratic_actual_ratio k hk

end AstralRatioChallenge
