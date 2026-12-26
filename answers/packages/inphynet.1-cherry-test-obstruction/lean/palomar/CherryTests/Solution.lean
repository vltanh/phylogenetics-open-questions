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

set_option synthInstance.maxSize 2048 in
theorem balanced_valid :
    (∀ i, Nontrivial (balancedSide i)) ∧
    (∀ i j, Compatible (balancedSide i) (balancedSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (balancedSide i)) →
      ∃ i, EquivalentSplit s (balancedSide i)) := by
  exact CherryTests.balanced_valid

set_option synthInstance.maxSize 2048 in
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

theorem stable_difference (r a b x y : ℝ) (hr : 0 ≤ r) (h : separated r a b)
    (hx : |x-a| ≤ r/2) (hy : |y-b| ≤ r/2) :
    (|x-y| ≤ r ↔ a = b) ∧ (r < x-y ↔ b < a) := by
  exact CherryTests.stable_difference r a b x y hr h hx hy

theorem stable_call (r a b c x y z : ℝ) (hr : 0 ≤ r)
    (hab : separated r a b) (hac : separated r a c) (hbc : separated r b c)
    (hx : |x-a| ≤ r/2) (hy : |y-b| ≤ r/2) (hz : |z-c| ≤ r/2) :
    call r x y z ↔ call 0 a b c := by
  exact CherryTests.stable_call r a b c x y z hr hab hac hbc hx hy hz

theorem singleton_call (a b : ℝ) (h : a ≠ b) :
    call 0 a b b ∧ ¬call 0 b a b ∧ ¬call 0 b b a := by
  exact CherryTests.singleton_call a b h

theorem double_call (a b c : ℝ) (hab : a ≠ b) (ha : c < a) (hb : c < b) :
    call 0 a b c ∧ call 0 b a c ∧ ¬call 0 c a b := by
  exact CherryTests.double_call a b c hab ha hb

theorem swap_rule {σ : Type*} (f : Fin 4 → σ) (hf : Function.Injective f)
    (h i : Fin 4) (y : σ) :
    spansCycle (f h) (Function.update f i y) ↔
      y = f i ∨ (y ∉ Set.range f ∧ i ≠ h) := by
  exact CherryTests.swap_rule f hf h i y

theorem four_resolutions (h : Fin 4) (side : Bool) :
    ∃ b : Bool, EquivalentSplit (fourSide 0 side) (fourSide h b) := by
  exact CherryTests.four_resolutions h side

theorem unit_metric {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι) :
    MetricD (unitD U) := by
  exact CherryTests.unit_metric U

theorem unit_margin {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι)
    (a b c d : α) (hd : FourDistinct a b c d) (hs : Supported U.side a b c d) :
    contrast (unitD U) a b c d ≤ -2 := by
  exact CherryTests.unit_margin U a b c d hd hs

theorem double_swap {σ : Type*} (h a x y : σ) (ha : a ≠ h)
    (hx : x ≠ h ∧ x ≠ a) (hy : y ≠ h ∧ y ≠ a) :
    spansCycle h ![h,a,x,y] ↔ x ≠ y := by
  exact CherryTests.double_swap h a x y ha hx hy

theorem unit_cherry {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) (a b : α) (hc : Cherry U.side a b) :
    OriginalTests (unitD U) a b := by
  exact CherryTests.unit_cherry U a b hc

theorem uniform_decode {κ α ι : Type*} [DecidableEq α] [Fintype ι]
    (decode : (κ → Prop) → TreeCode α ι) (r : ℝ) (F G : κ → ℝ × ℝ × ℝ)
    (hr : 0 ≤ r)
    (hp : ∀ j, separated r (F j).1 (F j).2.1 ∧ separated r (F j).1 (F j).2.2 ∧
      separated r (F j).2.1 (F j).2.2)
    (he : ∀ j, |(G j).1-(F j).1| ≤ r/2 ∧ |(G j).2.1-(F j).2.1| ≤ r/2 ∧
      |(G j).2.2-(F j).2.2| ≤ r/2) :
    unitD (decode (rowCall r G)) = unitD (decode (rowCall 0 F)) := by
  exact CherryTests.uniform_decode decode r F G hr hp he

theorem metric_consistency {κ α ι Ω : Type*} [DecidableEq α] [Fintype ι]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (decode : (κ → Prop) → TreeCode α ι) (r : ℕ → ℝ)
    (F : κ → ℝ × ℝ × ℝ) (G : ℕ → Ω → κ → ℝ × ℝ × ℝ)
    (hp : ∀ᶠ n in Filter.atTop, 0 ≤ r n ∧
      ∀ j, separated (r n) (F j).1 (F j).2.1 ∧ separated (r n) (F j).1 (F j).2.2 ∧
        separated (r n) (F j).2.1 (F j).2.2)
    (he : Filter.Tendsto (fun n => μ {ω | ¬ ∀ j, |(G n ω j).1-(F j).1| ≤ r n/2 ∧
        |(G n ω j).2.1-(F j).2.1| ≤ r n/2 ∧ |(G n ω j).2.2-(F j).2.2| ≤ r n/2})
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => μ {ω | unitD (decode (rowCall (r n) (G n ω))) ≠
      unitD (decode (rowCall 0 F))}) Filter.atTop (nhds 0) := by
  exact CherryTests.metric_consistency μ decode r F G hp he

theorem endpoint_order (a x y : ℕ) (h : a < x ∨ x < a) :
    ((a < x ∧ x < y) ∨ (y < x ∧ x < a)) ↔
      (if a < x then x < y else y < x) := by
  exact CherryTests.endpoint_order a x y h

theorem end_characterization {σ : Type*} (f : σ → ℕ) (i : σ) :
    (¬ ∃ j k, f j < f i ∧ f i < f k) ↔
    (∀ j, f i ≤ f j) ∨ (∀ k, f k ≤ f i) := by
  exact CherryTests.end_characterization f i

theorem cherry_margin {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι)
    (a b c d : α) (hd : FourDistinct a b c d) (hc : Cherry U.side a b) :
    contrast (unitD U) a b c d ≤ -2 ∧ contrast (unitD U) a b d c ≤ -2 := by
  exact CherryTests.cherry_margin U a b c d hd hc

theorem cluster_formula {α ι : Type*} (U : TreeCode α ι) (i : ι) (a b r : α)
    (ha : U.side i a ≠ U.side i r) (hb : U.side i b ≠ U.side i r)
    (hw : ∀ j, U.side j a ≠ U.side j r → U.side j b ≠ U.side j r →
      ∀ x, U.side i x ≠ U.side i r → U.side j x ≠ U.side j r) (k : α) :
    (¬Supported U.side a b k r) ↔ U.side i k ≠ U.side i r := by
  exact CherryTests.cluster_formula U i a b r ha hb hw k

theorem flat_parameters : ∃ g x₁ x₂ x₃ x₄ : ℝ,
    g ∈ Set.Ioo (0 : ℝ) 1 ∧ g ≠ 1/2 ∧
    x₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
    x₃ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₄ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - x₁ * ((1-g)^2*x₂ + g*(1-g)*(3-x₃) + g^2*x₄) = 0 := by
  exact CherryTests.flat_parameters

theorem conflicting_limits (p q : ℕ → ℝ) (h : ∀ i, p i + q i ≤ 1)
    (hp : Filter.Tendsto p Filter.atTop (nhds 1))
    (hq : Filter.Tendsto q Filter.atTop (nhds 1)) : False := by
  exact CherryTests.conflicting_limits p q h hp hq

theorem direction_conflict {α : Type*} (D : α → α → ℝ) (a b c d : α)
    (h : Tests D a b c d) : ¬ Tests D a c b d := by
  exact CherryTests.direction_conflict D a b c d h

end CherryTestsChallenge
