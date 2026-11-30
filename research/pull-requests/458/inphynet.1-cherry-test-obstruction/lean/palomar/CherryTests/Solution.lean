import CherryTests.Main

namespace CherryTestsChallenge
open CherryTests

theorem distance_contrast {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    contrast (distance s w p) a b c d =
      2 * (quartetWeight s w a c b d - quartetWeight s w a b c d) := by
  exact CherryTests.distance_contrast s w p a b c d hd

theorem tests_iff_supported {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (hc : ∀ i j, Compatible (s i) (s j))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    Tests (distance s w p) a b c d ↔ Supported s a b c d := by
  exact CherryTests.tests_iff_supported s hc w hw p a b c d hd

theorem original_tests_iff_cherry {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b x₀ y₀ : α) (hd₀ : FourDistinct a b x₀ y₀) :
    OriginalTests (distance U.side w p) a b ↔ Cherry U.side a b := by
  exact CherryTests.original_tests_iff_cherry U w hw p a b x₀ y₀ hd₀

theorem full_tests_iff_same_code {α ι κ : Type*} [DecidableEq α] [Fintype κ]
    (T : TreeCode α ι) (U : TreeCode α κ)
    (w : κ → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ) :
    FullTests T.side (distance U.side w p) ↔ SameCode T.side U.side := by
  exact CherryTests.full_tests_iff_same_code T U w hw p

theorem balanced_valid :
    (∀ i, Nontrivial (balancedSide i)) ∧
    (∀ i j, Compatible (balancedSide i) (balancedSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (balancedSide i)) →
      ∃ i, EquivalentSplit s (balancedSide i)) := by
  exact CherryTests.balanced_valid

theorem target_valid :
    (∀ i, Nontrivial (targetSide i)) ∧
    (∀ i j, Compatible (targetSide i) (targetSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (targetSide i)) →
      ∃ i, EquivalentSplit s (targetSide i)) := by
  exact CherryTests.target_valid

theorem target_cherries (a b : Taxon) (hab : a ≠ b) :
    Cherry targetSide a b ↔ SamePair a b 0 1 ∨ SamePair a b 4 5 := by
  exact CherryTests.target_cherries a b hab

theorem base_additive : distance balancedSide ![1, 2, 1] (fun _ => 1) = base := by
  exact CherryTests.base_additive

theorem base_metric : MetricD base := by
  exact CherryTests.base_metric

theorem base_original_tests : OriginalTests base 0 1 ∧ OriginalTests base 4 5 := by
  exact CherryTests.base_original_tests

theorem base_wrong_join :
    IsMinimum base 2 3 ∧
    (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 → score base 2 3 < score base i j) ∧
    ¬ Cherry targetSide 2 3 := by
  exact CherryTests.base_wrong_join

theorem all_nj_outcomes : outcomes 3 initial = {balancedSplits} := by
  exact CherryTests.all_nj_outcomes

theorem target_not_an_outcome : targetSplits ∉ outcomes 3 initial := by
  exact CherryTests.target_not_an_outcome

theorem wrong_pair_crosses_constraints : constraintBlock 2 ≠ constraintBlock 3 := by
  exact CherryTests.wrong_pair_crosses_constraints

theorem family_additive (p : Taxon → ℝ) (α β γ : ℝ) :
    distance balancedSide ![α, β, γ] p = family p α β γ := by
  exact CherryTests.family_additive p α β γ

theorem family_original_tests (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    OriginalTests (family p α β γ) 0 1 ∧ OriginalTests (family p α β γ) 4 5 := by
  exact CherryTests.family_original_tests p α β γ hα hβ hγ

theorem family_cherry_scores (p : Taxon → ℝ) (α β γ : ℝ) :
    score (family p α β γ) 0 1 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * α ∧
    score (family p α β γ) 2 3 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * β ∧
    score (family p α β γ) 4 5 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * γ := by
  exact CherryTests.family_cherry_scores p α β γ

theorem family_wrong_minimum_iff (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    IsMinimum (family p α β γ) 2 3 ↔ α ≤ β ∧ γ ≤ β := by
  exact CherryTests.family_wrong_minimum_iff p α β γ hα hβ hγ

theorem family_unique_wrong_iff (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 →
      score (family p α β γ) 2 3 < score (family p α β γ) i j) ↔
      α < β ∧ γ < β := by
  exact CherryTests.family_unique_wrong_iff p α β γ hα hβ hγ

theorem score_difference_bound (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he : 0 ≤ ε) (i j : Taxon) (hij : i ≠ j) (hp : ¬ SamePair i j 2 3) :
    |(score D i j - score D 2 3) - (score base i j - score base 2 3)| ≤ 12 * ε := by
  exact CherryTests.score_difference_bound D ε hs hz hc he i j hij hp

theorem stable_obstruction (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he0 : 0 ≤ ε) (he : ε < 1 / 3) :
    MetricD D ∧ OriginalTests D 0 1 ∧ OriginalTests D 4 5 ∧
      (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 → score D 2 3 < score D i j) := by
  exact CherryTests.stable_obstruction D ε hs hz hc he0 he

theorem boundary_metric : MetricD boundary := by
  exact CherryTests.boundary_metric

theorem boundary_tests : OriginalTests boundary 0 1 ∧ OriginalTests boundary 4 5 := by
  exact CherryTests.boundary_tests

theorem boundary_sharp :
    radiusClose boundary (1 / 3) ∧ |boundary 0 1 - base 0 1| = 1 / 3 ∧
      score boundary 0 1 = score boundary 2 3 ∧
      IsMinimum boundary 0 1 ∧ IsMinimum boundary 2 3 := by
  exact CherryTests.boundary_sharp

theorem four_minimum_correct (D : Fin 4 → Fin 4 → ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (h01 : OriginalTests D 0 1)
    (i j : Fin 4) (hm : IsMinimum D i j) :
    SamePair i j 0 1 ∨ SamePair i j 2 3 := by
  exact CherryTests.four_minimum_correct D hs hz h01 i j hm

theorem five_minimum_correct (D : Fin 5 → Fin 5 → ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (h01 : OriginalTests D 0 1)
    (h34 : OriginalTests D 3 4)
    (i j : Fin 5) (hm : IsMinimum D i j) :
    SamePair i j 0 1 ∨ SamePair i j 3 4 := by
  exact CherryTests.five_minimum_correct D hs hz h01 h34 i j hm

theorem five_reduction_preserves (D : Fin 5 → Fin 5 → ℝ)
    (hs : SymmetricD D) (h34 : OriginalTests D 3 4) :
    SymmetricD (reduceFive D) ∧ ZeroDiagonal (reduceFive D) ∧
      OriginalTests (reduceFive D) 0 1 := by
  exact CherryTests.five_reduction_preserves D hs h34

end CherryTestsChallenge
