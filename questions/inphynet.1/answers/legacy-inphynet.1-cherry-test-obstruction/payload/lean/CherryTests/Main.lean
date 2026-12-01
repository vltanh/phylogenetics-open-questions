import CherryTests.Geometry

namespace CherryTests

theorem balanced_valid :
    (∀ i, Nontrivial (balancedSide i)) ∧
    (∀ i j, Compatible (balancedSide i) (balancedSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (balancedSide i)) →
      ∃ i, EquivalentSplit s (balancedSide i)) := by
  decide

theorem target_valid :
    (∀ i, Nontrivial (targetSide i)) ∧
    (∀ i j, Compatible (targetSide i) (targetSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (targetSide i)) →
      ∃ i, EquivalentSplit s (targetSide i)) := by
  decide

theorem target_cherries (a b : Taxon) (hab : a ≠ b) :
    Cherry targetSide a b ↔ SamePair a b 0 1 ∨ SamePair a b 4 5 := by
  fin_cases a <;> fin_cases b <;> norm_num [SamePair] at * <;> decide

theorem base_additive : distance balancedSide ![1, 2, 1] (fun _ => 1) = base := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [distance, balancedSide, group, sep, base, Fin.sum_univ_succ]

theorem base_metric : MetricD base := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [base]
  · intro a; fin_cases a <;> norm_num [base]
  · intro a b hab; fin_cases a <;> fin_cases b <;> norm_num [base] at *
  · intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [base]

theorem base_original_tests : OriginalTests base 0 1 ∧ OriginalTests base 4 5 := by
  constructor <;> intro x y hd <;> fin_cases x <;> fin_cases y <;>
    norm_num [FourDistinct, Tests, base] at *

theorem base_score_gap (i j : Taxon) (hij : i ≠ j) (hp : ¬ SamePair i j 2 3) :
    4 ≤ score base i j - score base 2 3 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [SamePair, score, base, Fin.sum_univ_succ] at *

theorem base_wrong_join :
    IsMinimum base 2 3 ∧
    (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 → score base 2 3 < score base i j) ∧
    ¬ Cherry targetSide 2 3 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        norm_num [score, base, Fin.sum_univ_succ] at *
  · intro i j hij hp
    have h := base_score_gap i j hij hp
    linarith
  · decide

theorem all_nj_outcomes : outcomes 3 initial = {balancedSplits} := by
  decide

theorem target_not_an_outcome : targetSplits ∉ outcomes 3 initial := by
  rw [all_nj_outcomes]
  decide

theorem wrong_pair_crosses_constraints : constraintBlock 2 ≠ constraintBlock 3 := by
  decide

theorem family_additive (p : Taxon → ℝ) (α β γ : ℝ) :
    distance balancedSide ![α, β, γ] p = family p α β γ := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [distance, balancedSide, group, sep, family, Fin.sum_univ_succ] <;> ring

theorem family_original_tests (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    OriginalTests (family p α β γ) 0 1 ∧ OriginalTests (family p α β γ) 4 5 := by
  constructor <;> intro x y hd <;> fin_cases x <;> fin_cases y <;>
    norm_num [FourDistinct, Tests, family, group] at * <;> constructor <;> linarith

theorem family_cherry_scores (p : Taxon → ℝ) (α β γ : ℝ) :
    score (family p α β γ) 0 1 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * α ∧
    score (family p α β γ) 2 3 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * β ∧
    score (family p α β γ) 4 5 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * γ := by
  norm_num [score, family, group, Fin.sum_univ_succ]
  constructor
  · ring
  · constructor <;> ring

theorem family_wrong_minimum_iff (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    IsMinimum (family p α β γ) 2 3 ↔ α ≤ β ∧ γ ≤ β := by
  constructor
  · intro h
    have h1 := h.2 0 1 (by decide)
    have h2 := h.2 4 5 (by decide)
    rcases family_cherry_scores p α β γ with ⟨e1, e2, e3⟩
    rw [e2, e1] at h1
    rw [e2, e3] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by decide, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [score, family, group, Fin.sum_univ_succ] at * <;> linarith

theorem family_unique_wrong_iff (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 →
      score (family p α β γ) 2 3 < score (family p α β γ) i j) ↔
      α < β ∧ γ < β := by
  constructor
  · intro h
    have h1 := h 0 1 (by decide) (by decide)
    have h2 := h 4 5 (by decide) (by decide)
    rcases family_cherry_scores p α β γ with ⟨e1, e2, e3⟩
    rw [e2, e1] at h1
    rw [e2, e3] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ i j hij hp
    fin_cases i <;> fin_cases j <;>
      norm_num [SamePair, score, family, group, Fin.sum_univ_succ] at * <;> linarith

theorem base_entry_lower (a b : Taxon) (hab : a ≠ b) : 2 ≤ base a b := by
  fin_cases a <;> fin_cases b <;> norm_num [base] at *

theorem base_triangle_margin (a b c : Taxon) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : 2 ≤ base a c + base c b - base a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [base] at *

theorem base_cherry_margin (a b x y : Taxon)
    (hp : SamePair a b 0 1 ∨ SamePair a b 4 5) (hd : FourDistinct a b x y) :
    base a b + base x y + 2 ≤ base a x + base b y ∧
    base a b + base x y + 2 ≤ base a y + base b x := by
  rcases hp with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    fin_cases x <;> fin_cases y <;> norm_num [FourDistinct, base] at *

theorem close_bounds (D : Taxon → Taxon → ℝ) (ε : ℝ) (hc : radiusClose D ε)
    (a b : Taxon) (hab : a ≠ b) : base a b - ε ≤ D a b ∧ D a b ≤ base a b + ε := by
  have h := abs_le.mp (hc a b hab)
  constructor <;> linarith

theorem stable_metric (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he : ε < 1 / 3) : MetricD D := by
  have hp (a b : Taxon) (hab : a ≠ b) : 0 < D a b := by
    have h1 := (close_bounds D ε hc a b hab).1
    have h2 := base_entry_lower a b hab
    linarith
  refine ⟨hs, hz, hp, ?_⟩
  intro a b c
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c; simp [hz]
    · have h1 := hp a c hac
      have h2 := hp c a (Ne.symm hac)
      rw [hz]
      linarith
  · by_cases hac : a = c
    · subst c; simp [hz]
    · by_cases hbc : b = c
      · subst c; simp [hz]
      · have h1 := close_bounds D ε hc a b hab
        have h2 := close_bounds D ε hc a c hac
        have h3 := close_bounds D ε hc c b (Ne.symm hbc)
        have h4 := base_triangle_margin a b c hab hac hbc
        linarith

theorem stable_tests (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hc : radiusClose D ε) (he : ε < 1 / 3) :
    OriginalTests D 0 1 ∧ OriginalTests D 4 5 := by
  have htest (a b x y : Taxon) (hp : SamePair a b 0 1 ∨ SamePair a b 4 5)
      (hd : FourDistinct a b x y) : Tests D a b x y := by
    rcases hd with ⟨hab, hax, hay, hbx, hby, hxy⟩
    have h1 := close_bounds D ε hc a b hab
    have h2 := close_bounds D ε hc x y hxy
    have h3 := close_bounds D ε hc a x hax
    have h4 := close_bounds D ε hc a y hay
    have h5 := close_bounds D ε hc b x hbx
    have h6 := close_bounds D ε hc b y hby
    have hm := base_cherry_margin a b x y hp ⟨hab, hax, hay, hbx, hby, hxy⟩
    constructor <;> linarith
  exact ⟨fun x y hd => htest 0 1 x y (by decide) hd,
    fun x y hd => htest 4 5 x y (by decide) hd⟩

theorem score_difference_bound (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he : 0 ≤ ε) (i j : Taxon) (hij : i ≠ j) (hp : ¬ SamePair i j 2 3) :
    |(score D i j - score D 2 3) - (score base i j - score base 2 3)| ≤ 12 * ε := by
  have h01 := close_bounds D ε hc 0 1 (by decide)
  have s10 := hs 1 0
  have h02 := close_bounds D ε hc 0 2 (by decide)
  have s20 := hs 2 0
  have h03 := close_bounds D ε hc 0 3 (by decide)
  have s30 := hs 3 0
  have h04 := close_bounds D ε hc 0 4 (by decide)
  have s40 := hs 4 0
  have h05 := close_bounds D ε hc 0 5 (by decide)
  have s50 := hs 5 0
  have h12 := close_bounds D ε hc 1 2 (by decide)
  have s21 := hs 2 1
  have h13 := close_bounds D ε hc 1 3 (by decide)
  have s31 := hs 3 1
  have h14 := close_bounds D ε hc 1 4 (by decide)
  have s41 := hs 4 1
  have h15 := close_bounds D ε hc 1 5 (by decide)
  have s51 := hs 5 1
  have h23 := close_bounds D ε hc 2 3 (by decide)
  have s32 := hs 3 2
  have h24 := close_bounds D ε hc 2 4 (by decide)
  have s42 := hs 4 2
  have h25 := close_bounds D ε hc 2 5 (by decide)
  have s52 := hs 5 2
  have h34 := close_bounds D ε hc 3 4 (by decide)
  have s43 := hs 4 3
  have h35 := close_bounds D ε hc 3 5 (by decide)
  have s53 := hs 5 3
  have h45 := close_bounds D ε hc 4 5 (by decide)
  have s54 := hs 5 4
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  have z3 := hz 3
  have z4 := hz 4
  have z5 := hz 5
  apply abs_le.mpr
  fin_cases i <;> fin_cases j <;>
    norm_num [SamePair, score, base, Fin.sum_univ_succ] at * <;>
    constructor <;> linarith

theorem stable_wrong_join (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he0 : 0 ≤ ε) (he : ε < 1 / 3) (i j : Taxon)
    (hij : i ≠ j) (hp : ¬ SamePair i j 2 3) : score D 2 3 < score D i j := by
  have hb := base_score_gap i j hij hp
  have hr := (abs_le.mp (score_difference_bound D ε hs hz hc he0 i j hij hp)).1
  linarith

theorem stable_obstruction (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he0 : 0 ≤ ε) (he : ε < 1 / 3) :
    MetricD D ∧ OriginalTests D 0 1 ∧ OriginalTests D 4 5 ∧
      (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 → score D 2 3 < score D i j) := by
  exact ⟨stable_metric D ε hs hz hc he, (stable_tests D ε hc he).1,
    (stable_tests D ε hc he).2, stable_wrong_join D ε hs hz hc he0 he⟩

theorem boundary_metric : MetricD boundary := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [boundary, base, boundaryDirection]
  · intro i; fin_cases i <;> norm_num [boundary, base, boundaryDirection]
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      norm_num [boundary, base, boundaryDirection] at *
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [boundary, base, boundaryDirection]

theorem boundary_tests : OriginalTests boundary 0 1 ∧ OriginalTests boundary 4 5 := by
  constructor <;> intro x y hd <;> fin_cases x <;> fin_cases y <;>
    norm_num [FourDistinct, Tests, boundary, base, boundaryDirection] at *

theorem boundary_sharp :
    radiusClose boundary (1 / 3) ∧ |boundary 0 1 - base 0 1| = 1 / 3 ∧
      score boundary 0 1 = score boundary 2 3 ∧
      IsMinimum boundary 0 1 ∧ IsMinimum boundary 2 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      norm_num [boundary, base, boundaryDirection] at *
  · norm_num [boundary, base, boundaryDirection]
  · norm_num [score, boundary, base, boundaryDirection, Fin.sum_univ_succ]
  · refine ⟨by decide, ?_⟩
    intro i j hij; fin_cases i <;> fin_cases j <;>
      norm_num [score, boundary, base, boundaryDirection, Fin.sum_univ_succ] at *
  · refine ⟨by decide, ?_⟩
    intro i j hij; fin_cases i <;> fin_cases j <;>
      norm_num [score, boundary, base, boundaryDirection, Fin.sum_univ_succ] at *

theorem four_minimum_correct (D : Fin 4 → Fin 4 → ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (h01 : OriginalTests D 0 1)
    (i j : Fin 4) (hm : IsMinimum D i j) :
    SamePair i j 0 1 ∨ SamePair i j 2 3 := by
  have hne := hm.1
  have m01 := hm.2 0 1 (by decide)
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s30 := hs 3 0
  have s21 := hs 2 1
  have s31 := hs 3 1
  have s32 := hs 3 2
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  have z3 := hz 3
  have t0 := h01 2 3 (by decide)
  fin_cases i <;> fin_cases j <;>
    norm_num [SamePair, Tests, score, Fin.sum_univ_succ] at * <;> linarith

theorem five_minimum_correct (D : Fin 5 → Fin 5 → ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (h01 : OriginalTests D 0 1)
    (h34 : OriginalTests D 3 4)
    (i j : Fin 5) (hm : IsMinimum D i j) :
    SamePair i j 0 1 ∨ SamePair i j 3 4 := by
  have hne := hm.1
  have m01 := hm.2 0 1 (by decide)
  have m34 := hm.2 3 4 (by decide)
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s30 := hs 3 0
  have s40 := hs 4 0
  have s21 := hs 2 1
  have s31 := hs 3 1
  have s41 := hs 4 1
  have s32 := hs 3 2
  have s42 := hs 4 2
  have s43 := hs 4 3
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  have z3 := hz 3
  have z4 := hz 4
  have t0 := h01 2 3 (by decide)
  have t1 := h01 2 4 (by decide)
  have t2 := h01 3 4 (by decide)
  have t3 := h34 0 1 (by decide)
  have t4 := h34 0 2 (by decide)
  have t5 := h34 1 2 (by decide)
  fin_cases i <;> fin_cases j <;>
    norm_num [SamePair, Tests, score, Fin.sum_univ_succ] at * <;> linarith

theorem five_reduction_preserves (D : Fin 5 → Fin 5 → ℝ)
    (hs : SymmetricD D) (h34 : OriginalTests D 3 4) :
    SymmetricD (reduceFive D) ∧ ZeroDiagonal (reduceFive D) ∧
      OriginalTests (reduceFive D) 0 1 := by
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s30 := hs 3 0
  have s40 := hs 4 0
  have s21 := hs 2 1
  have s31 := hs 3 1
  have s41 := hs 4 1
  have s32 := hs 3 2
  have s42 := hs 4 2
  have s43 := hs 4 3
  have t0 := h34 0 2 (by decide)
  have t1 := h34 1 2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [reduceFive] <;> linarith
  · intro i; fin_cases i <;> norm_num [reduceFive]
  · intro x y hd; fin_cases x <;> fin_cases y <;>
      norm_num [FourDistinct, Tests, reduceFive] at * <;> constructor <;> linarith


end CherryTests
