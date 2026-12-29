import CherryTests.Geometry

namespace CherryTests

set_option synthInstance.maxSize 2048 in
theorem balanced_valid :
    (∀ i, Nontrivial (balancedSide i)) ∧
    (∀ i j, Compatible (balancedSide i) (balancedSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (balancedSide i)) →
      ∃ i, EquivalentSplit s (balancedSide i)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Nontrivial FourDistinct Displays
    decide +kernel
  · unfold Compatible Displays
    decide +kernel
  · intro s
    have hs : s = ![s 0, s 1, s 2, s 3, s 4, s 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hs]
    generalize s 0 = a, s 1 = b, s 2 = c, s 3 = d, s 4 = e, s 5 = f
    revert a b c d e f
    unfold Nontrivial Compatible EquivalentSplit FourDistinct Displays
    decide +kernel

set_option synthInstance.maxSize 2048 in
theorem target_valid :
    (∀ i, Nontrivial (targetSide i)) ∧
    (∀ i j, Compatible (targetSide i) (targetSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (targetSide i)) →
      ∃ i, EquivalentSplit s (targetSide i)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Nontrivial FourDistinct Displays
    decide +kernel
  · unfold Compatible Displays
    decide +kernel
  · intro s
    have hs : s = ![s 0, s 1, s 2, s 3, s 4, s 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hs]
    generalize s 0 = a, s 1 = b, s 2 = c, s 3 = d, s 4 = e, s 5 = f
    revert a b c d e f
    unfold Nontrivial Compatible EquivalentSplit FourDistinct Displays
    decide +kernel

theorem target_cherries (a b : Taxon) (hab : a ≠ b) :
    Cherry targetSide a b ↔ SamePair a b 0 1 ∨ SamePair a b 4 5 := by
  revert a b
  unfold Cherry EquivalentSplit SamePair
  decide +kernel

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
  · unfold Cherry EquivalentSplit
    decide +kernel

theorem all_nj_outcomes : outcomes 3 initial = {balancedSplits} := by
  decide +kernel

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
    have h1 := h 0 1 (by decide) (by unfold SamePair; decide)
    have h2 := h 4 5 (by decide) (by unfold SamePair; decide)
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
  unfold ZeroDiagonal at hz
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
  exact ⟨fun x y hd => htest 0 1 x y (by unfold SamePair; decide) hd,
    fun x y hd => htest 4 5 x y (by unfold SamePair; decide) hd⟩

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
  have t0 := h01 2 3 (by unfold FourDistinct; decide)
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
  have t0 := h01 2 3 (by unfold FourDistinct; decide)
  have t1 := h01 2 4 (by unfold FourDistinct; decide)
  have t2 := h01 3 4 (by unfold FourDistinct; decide)
  have t3 := h34 0 1 (by unfold FourDistinct; decide)
  have t4 := h34 0 2 (by unfold FourDistinct; decide)
  have t5 := h34 1 2 (by unfold FourDistinct; decide)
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
  have t0 := h34 0 2 (by unfold FourDistinct; decide)
  have t1 := h34 1 2 (by unfold FourDistinct; decide)
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [reduceFive] <;> linarith
  · intro i; fin_cases i <;> norm_num [reduceFive]
  · intro x y hd; fin_cases x <;> fin_cases y <;>
      norm_num [FourDistinct, Tests, reduceFive] at * <;> constructor <;> linarith


theorem stable_difference (r a b x y : ℝ) (hr : 0 ≤ r) (h : separated r a b)
    (hx : |x-a| ≤ r/2) (hy : |y-b| ≤ r/2) :
    (|x-y| ≤ r ↔ a = b) ∧ (r < x-y ↔ b < a) := by
  rcases abs_le.mp hx with ⟨hx1,hx2⟩
  rcases abs_le.mp hy with ⟨hy1,hy2⟩
  rcases h with h|h
  · subst a
    rw [abs_le]
    constructor <;> constructor <;> intro <;> (try constructor) <;> linarith
  · rcases lt_abs.mp h with h|h
    all_goals
      rw [abs_le]
      constructor <;> constructor <;> intro <;> linarith

theorem stable_call (r a b c x y z : ℝ) (hr : 0 ≤ r)
    (hab : separated r a b) (hac : separated r a c) (hbc : separated r b c)
    (hx : |x-a| ≤ r/2) (hy : |y-b| ≤ r/2) (hz : |z-c| ≤ r/2) :
    call r x y z ↔ call 0 a b c := by
  obtain ⟨h1,h2⟩ := stable_difference r a b x y hr hab hx hy
  obtain ⟨h3,h4⟩ := stable_difference r a c x z hr hac hx hz
  have h5 := (stable_difference r b c y z hr hbc hy hz).1
  unfold call
  rw [h5,← not_le,← not_le,h1,h3,h2,h4]
  simp [sub_eq_zero,abs_pos,sub_pos]

theorem singleton_call (a b : ℝ) (h : a ≠ b) :
    call 0 a b b ∧ ¬call 0 b a b ∧ ¬call 0 b b a := by
  simp [call,sub_eq_zero,h,Ne.symm h]

theorem double_call (a b c : ℝ) (hab : a ≠ b) (ha : c < a) (hb : c < b) :
    call 0 a b c ∧ call 0 b a c ∧ ¬call 0 c a b := by
  simp [call,sub_eq_zero,abs_pos,sub_pos,hab,Ne.symm hab,ha.ne',hb.ne',ha,hb,
    not_lt.mpr ha.le,not_lt.mpr hb.le]

theorem swap_rule {σ : Type*} (f : Fin 4 → σ) (hf : Function.Injective f)
    (h i : Fin 4) (y : σ) :
    spansCycle (f h) (Function.update f i y) ↔
      y = f i ∨ (y ∉ Set.range f ∧ i ≠ h) := by
  constructor
  · rintro ⟨hinj,j,hj⟩
    by_cases he : y = f i
    · exact Or.inl he
    right
    have hy : y ∉ Set.range f := by
      rintro ⟨k,hk⟩
      have hki : k ≠ i := by rintro rfl; exact he hk.symm
      exact hki (hinj (by simp [Function.update_of_ne hki,hk]))
    refine ⟨hy,?_⟩
    rintro rfl
    by_cases hji : j = i
    · subst j
      exact he (by simpa using hj)
    · rw [Function.update_of_ne hji] at hj
      exact hji (hf hj)
  · rintro (he|⟨hy,hih⟩)
    · rw [he,Function.update_eq_self]
      exact ⟨hf,⟨h,rfl⟩⟩
    refine ⟨?_,⟨h,Function.update_of_ne (Ne.symm hih) _ _⟩⟩
    intro j k hjk
    by_cases hj : j = i <;> by_cases hk : k = i
    · exact hj.trans hk.symm
    · subst j
      exact False.elim (hy ⟨k,by simpa [Function.update_of_ne hk] using hjk.symm⟩)
    · subst k
      exact False.elim (hy ⟨j,by simpa [Function.update_of_ne hj] using hjk⟩)
    · exact hf (by simpa [Function.update_of_ne hj,Function.update_of_ne hk] using hjk)

theorem four_resolutions (h : Fin 4) (side : Bool) :
    ∃ b : Bool, EquivalentSplit (fourSide 0 side) (fourSide h b) := by
  fin_cases h <;> cases side <;> first | exact ⟨true, by unfold EquivalentSplit; decide⟩ |
    exact ⟨false, by unfold EquivalentSplit; decide⟩

theorem unit_metric {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι) :
    MetricD (unitD U) := by
  have hn (a b : α) : 0 ≤ ∑ i, sep (U.side i) a b :=
    Finset.sum_nonneg fun i _ => by unfold sep; split <;> norm_num
  refine ⟨distance_symmetric _ _ _,?_,?_,?_⟩
  · intro a; simp [unitD,distance]
  · intro a b hab
    simp only [unitD,distance,ite_eq_right hab,one_mul]
    linarith [hn a b]
  · intro a b c
    have hu : (∑ i, sep (U.side i) a b) ≤
        (∑ i, sep (U.side i) a c) + ∑ i, sep (U.side i) c b := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      unfold sep
      split_ifs <;> norm_num
      grind
    simp only [unitD,distance,one_mul]
    have h1 := hn a b
    have h2 := hn a c
    have h3 := hn c b
    split_ifs <;> subst_vars <;> first | contradiction | linarith

theorem unit_margin {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι)
    (a b c d : α) (hd : FourDistinct a b c d) (hs : Supported U.side a b c d) :
    contrast (unitD U) a b c d ≤ -2 := by
  classical
  obtain ⟨i,hi⟩ := hs
  have hz : quartetWeight U.side (fun _ => 1) a c b d = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (fun h => U.compatible i j a b c d ⟨hi,h⟩)
  have ho : 1 ≤ quartetWeight U.side (fun _ => 1) a b c d := by
    have hn (j : ι) (_ : j ∈ Finset.univ) : (0:ℝ) ≤ if Displays (U.side j) a b c d then 1 else 0 := by
      split <;> norm_num
    have he := Finset.single_le_sum hn (Finset.mem_univ i)
    rw [ite_eq_left hi] at he
    exact he
  unfold unitD
  rw [distance_contrast _ _ _ _ _ _ _ hd,hz]
  linarith

theorem double_swap {σ : Type*} (h a x y : σ) (ha : a ≠ h)
    (hx : x ≠ h ∧ x ≠ a) (hy : y ≠ h ∧ y ≠ a) :
    spansCycle h ![h,a,x,y] ↔ x ≠ y := by
  constructor
  · intro hs he
    exact (by decide : (2 : Fin 4) ≠ 3) (hs.1 (show (![h,a,x,y] : Fin 4 → σ) 2 =
      (![h,a,x,y] : Fin 4 → σ) 3 from he))
  · intro hxy
    refine ⟨?_,⟨0,rfl⟩⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at * <;> grind

theorem unit_cherry {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) (a b : α) (hc : Cherry U.side a b) :
    OriginalTests (unitD U) a b := by
  intro x y hd
  exact (original_tests_iff_cherry U (fun _ => 1) (fun _ => zero_lt_one)
    (fun _ => 1) a b x y hd).mpr hc x y hd

theorem uniform_decode {κ α ι : Type*} [DecidableEq α] [Fintype ι]
    (decode : (κ → Prop) → TreeCode α ι) (r : ℝ) (F G : κ → ℝ × ℝ × ℝ)
    (hr : 0 ≤ r)
    (hp : ∀ j, separated r (F j).1 (F j).2.1 ∧ separated r (F j).1 (F j).2.2 ∧
      separated r (F j).2.1 (F j).2.2)
    (he : ∀ j, |(G j).1-(F j).1| ≤ r/2 ∧ |(G j).2.1-(F j).2.1| ≤ r/2 ∧
      |(G j).2.2-(F j).2.2| ≤ r/2) :
    unitD (decode (rowCall r G)) = unitD (decode (rowCall 0 F)) := by
  have eq : rowCall r G = rowCall 0 F := by
    funext j
    exact propext (stable_call _ _ _ _ _ _ _ hr (hp j).1 (hp j).2.1 (hp j).2.2
      (he j).1 (he j).2.1 (he j).2.2)
  rw [eq]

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
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hp] with n hn
  apply MeasureTheory.measure_mono
  intro ω hω hgood
  exact hω (uniform_decode decode (r n) F (G n ω) hn.1 hn.2 hgood)

theorem endpoint_order (a x y : ℕ) (h : a < x ∨ x < a) :
    ((a < x ∧ x < y) ∨ (y < x ∧ x < a)) ↔
      (if a < x then x < y else y < x) := by
  split <;> omega

theorem end_characterization {σ : Type*} (f : σ → ℕ) (i : σ) :
    (¬ ∃ j k, f j < f i ∧ f i < f k) ↔
    (∀ j, f i ≤ f j) ∨ (∀ k, f k ≤ f i) := by
  simp only [not_exists,not_and]
  constructor
  · intro h
    by_cases ha : ∀ j, f i ≤ f j
    · exact Or.inl ha
    push Not at ha
    obtain ⟨j,hj⟩ := ha
    exact Or.inr fun k => le_of_not_gt (h j k hj)
  · rintro (h|h) j k hj
    · exact False.elim ((not_lt_of_ge (h j)) hj)
    · exact not_lt_of_ge (h k)

theorem cherry_margin {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι)
    (a b c d : α) (hd : FourDistinct a b c d) (hc : Cherry U.side a b) :
    contrast (unitD U) a b c d ≤ -2 ∧ contrast (unitD U) a b d c ≤ -2 := by
  have h (x y : α) (hxy : FourDistinct a b x y) : Supported U.side a b x y := by
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,(equivalent_displays hi a b x y).mp (cherry_displays a b x y hxy)⟩
  have hd' : FourDistinct a b d c := by unfold FourDistinct at *; aesop
  exact ⟨unit_margin U a b c d hd (h c d hd),unit_margin U a b d c hd' (h d c hd')⟩

theorem cluster_formula {α ι : Type*} (U : TreeCode α ι) (i : ι) (a b r : α)
    (ha : U.side i a ≠ U.side i r) (hb : U.side i b ≠ U.side i r)
    (hw : ∀ j, U.side j a ≠ U.side j r → U.side j b ≠ U.side j r →
      ∀ x, U.side i x ≠ U.side i r → U.side j x ≠ U.side j r) (k : α) :
    (¬Supported U.side a b k r) ↔ U.side i k ≠ U.side i r := by
  constructor
  · intro h he
    apply h
    refine ⟨i,?_,he,?_⟩
    · cases h1 : U.side i r <;> cases h2 : U.side i a <;> cases h3 : U.side i b <;>
        simp_all
    · exact he.symm ▸ ha
  · rintro hk ⟨j,h1,h2,h3⟩
    apply hw j _ _ k hk h2
    · rw [← h2]; exact h3
    · rw [← h1,← h2]; exact h3

theorem flat_parameters : ∃ g x₁ x₂ x₃ x₄ : ℝ,
    g ∈ Set.Ioo (0 : ℝ) 1 ∧ g ≠ 1/2 ∧
    x₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
    x₃ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₄ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - x₁ * ((1-g)^2*x₂ + g*(1-g)*(3-x₃) + g^2*x₄) = 0 := by
  refine ⟨1/3,18/19,9/10,1/2,9/10,?_⟩
  norm_num [Set.mem_Ioo]

theorem conflicting_limits (p q : ℕ → ℝ) (h : ∀ i, p i + q i ≤ 1)
    (hp : Filter.Tendsto p Filter.atTop (nhds 1))
    (hq : Filter.Tendsto q Filter.atTop (nhds 1)) : False := by
  have hh : (1:ℝ)+1 ≤ 1 :=
    le_of_tendsto (hp.add hq) (Filter.Eventually.of_forall h)
  norm_num at hh

theorem direction_conflict {α : Type*} (D : α → α → ℝ) (a b c d : α)
    (h : Tests D a b c d) : ¬ Tests D a c b d := by
  exact fun g => (not_lt_of_ge h.1.le) g.1
end CherryTests
