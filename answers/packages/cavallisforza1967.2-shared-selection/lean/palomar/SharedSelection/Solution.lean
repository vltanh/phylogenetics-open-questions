module

public import SharedSelection.Main

public section

open scoped BigOperators
open SharedSelection

namespace SharedSelectionChallenge

theorem tip_covariance {n r : ℕ} (T : RootedTopology n) (b : Lengths n)
    (w : Clade n → Fin r → ℝ) (variance : Fin r → ℝ) :
    (fun i j => ∑ C ∈ T.clades, ∑ D ∈ T.clades,
      indicator C i * incrementCov b w variance C D * indicator D j) =
      covariance T b (cumulative T w) variance := by
  exact SharedSelection.tip_covariance T b w variance

theorem ou_depth_strict_mono (α σ H : ℝ) (ha : 0 < α) (hs : 0 < σ) :
    StrictMono (ouDepth α σ H) := by
  exact SharedSelection.ou_depth_strict_mono α σ H ha hs

theorem brownian_recovers_tree {n : ℕ} (_hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (_hc : isClock T b) (_hc' : isClock U b')
    (hb : ∀ C ∈ T.clades, 0 < b C) (hb' : ∀ C ∈ U.clades, 0 < b' C)
    (heq : brownian T b = brownian U b') : sameTree T U b b' := by
  exact SharedSelection.brownian_recovers_tree _hn T U b b' _hc _hc' hb hb' heq

theorem diagonal_contrast_recovery {n r : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (V : Exposure n r)
    (variance variance' : Fin r → ℝ) (reference : Fin n)
    (hk : ∀ u : Fin r → ℝ, (∀ i, contrasts reference V u i = 0) →
      ∃ c : ℝ, ∀ i j, environmental V u i j = c)
    (ha : admissible T b variance) (ha' : admissible U b' variance')
    (heq : covariance T b V variance = covariance U b' V variance') :
    sameTree T U b b' ∧ environmental V variance = environmental V variance' := by
  exact SharedSelection.diagonal_contrast_recovery hn T U b b' V variance variance' reference hk ha ha' heq

theorem one_exposure_recovery {n : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (V : Exposure n 1)
    (variance variance' : Fin 1 → ℝ) (hv : ∀ i, 0 ≤ V i 0)
    (ha : admissible T b variance) (ha' : admissible U b' variance')
    (heq : covariance T b V variance = covariance U b' V variance') :
    sameTree T U b b' ∧ environmental V variance = environmental V variance' := by
  exact SharedSelection.one_exposure_recovery hn T U b b' V variance variance' hv ha ha' heq

theorem covariance_feasibility {n r : ℕ} (T : RootedTopology n)
    (V : Exposure n r) (S : Covariance n) :
    (∃ b variance, admissible T b variance ∧ covariance T b V variance = S) ↔
      ∃ b variance h ε, 0 < ε ∧ ε ≤ 1 ∧ commonHeight T b h ∧
        (∀ C ∈ T.clades, ε ≤ b C) ∧ (∀ g, 0 ≤ variance g) ∧ covariance T b V variance = S := by
  exact SharedSelection.covariance_feasibility T V S

theorem collision_feasibility {n r : ℕ} (T U : RootedTopology n)
    (V : Exposure n r) :
    (∃ b b' variance variance', admissible T b variance ∧ admissible U b' variance' ∧
      covariance T b V variance = covariance U b' V variance') ↔
    (∃ b b' variance variance', isClock T b ∧ isClock U b' ∧
      (∀ C ∈ T.clades, 1 ≤ b C) ∧ (∀ C ∈ U.clades, 1 ≤ b' C) ∧
      (∀ g, 0 ≤ variance g) ∧ (∀ g, 0 ≤ variance' g) ∧
      covariance T b V variance = covariance U b' V variance') := by
  exact SharedSelection.collision_feasibility T U V

theorem quartet_collision (h a η : ℝ) (_ha : 0 < a) (_hah : a < h) (_hη : 0 < η) :
    ∃ (T U : RootedTopology 4),
      T.clades = quartetTips ∪ quartetPairsA ∧ U.clades = quartetTips ∪ quartetPairsB ∧
      ∃ (b b' : Lengths 4) (variance variance' : Fin 4 → ℝ),
        (∀ C ∈ T.clades, b C = if C ∈ quartetPairsA then a else h - a) ∧
        (∀ C ∈ U.clades, b' C = if C ∈ quartetPairsB then a else h - a) ∧
        (∀ g, variance g = if g = 0 ∨ g = 1 then η else η + a) ∧
        (∀ g, variance' g = if g = 0 ∨ g = 1 then η + a else η) ∧
        commonHeight T b h ∧ commonHeight U b' h ∧
        covariance T b quartetV variance = covariance U b' quartetV variance' := by
  exact SharedSelection.quartet_collision h a η _ha _hah _hη

theorem positive_quartet_collision (h a η : ℝ) (ha : 0 < a) (hah : a < h) (hη : 0 < η) :
    ∃ (T U : RootedTopology 4) (b b' : Lengths 4) (variance variance' : Fin 4 → ℝ),
      T.clades ≠ U.clades ∧ commonHeight T b h ∧ commonHeight U b' h ∧
      (∀ C ∈ T.clades, 0 < b C) ∧ (∀ C ∈ U.clades, 0 < b' C) ∧
      (∀ g, 0 < variance g) ∧ (∀ g, 0 < variance' g) ∧
      covariance T b quartetV variance = covariance U b' quartetV variance' := by
  exact SharedSelection.positive_quartet_collision h a η ha hah hη

end SharedSelectionChallenge
