import CherryTests.Defs

namespace CherryTests

theorem displays_swap_right {α : Type*} (s : Split α) (a b c d : α) :
    Displays s a b c d ↔ Displays s a b d c := by
  unfold Displays
  aesop

theorem displays_swap_left {α : Type*} (s : Split α) (a b c d : α) :
    Displays s a b c d ↔ Displays s b a c d := by
  unfold Displays
  aesop

theorem displays_swap_pairs {α : Type*} (s : Split α) (a b c d : α) :
    Displays s a b c d ↔ Displays s c d a b := by
  unfold Displays
  aesop

theorem equivalent_displays {α : Type*} {s t : Split α}
    (h : EquivalentSplit s t) (a b c d : α) :
    Displays s a b c d ↔ Displays t a b c d := by
  unfold Displays
  exact and_congr (h a b) (and_congr (h c d) (not_congr (h a c)))

theorem compatible_symm {α : Type*} {s t : Split α}
    (h : Compatible s t) : Compatible t s := by
  intro a b c d hc
  exact h a c b d ⟨hc.2, hc.1⟩

theorem crossing_distinct {α : Type*} {s t : Split α} {a b c d : α}
    (h : Displays s a b c d ∧ Displays t a c b d) : FourDistinct a b c d := by
  rcases h with ⟨⟨hs1, hs2, hs3⟩, ⟨ht1, ht2, ht3⟩⟩
  unfold FourDistinct
  aesop

theorem distance_symmetric {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (p : α → ℝ) : SymmetricD (distance s w p) := by
  intro a b
  by_cases h : a = b
  · subst b; rfl
  · simp [distance, h, Ne.symm h, sep, eq_comm, add_comm]

open scoped Classical in
theorem split_contrast {α : Type*} (s : Split α) (a b c d : α) :
    sep s a b + sep s c d - sep s a c - sep s b d =
      (if Displays s a c b d then 2 else 0) -
      (if Displays s a b c d then 2 else 0) := by
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> cases hd : s d <;>
    norm_num [sep, Displays, ha, hb, hc, hd]

theorem distance_contrast {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    contrast (distance s w p) a b c d =
      2 * (quartetWeight s w a c b d - quartetWeight s w a b c d) := by
  classical
  rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hterm (i : ι) :
      w i * (sep (s i) a b + sep (s i) c d - sep (s i) a c - sep (s i) b d) =
      2 * ((if Displays (s i) a c b d then w i else 0) -
        (if Displays (s i) a b c d then w i else 0)) := by
    rw [split_contrast]
    split_ifs <;> ring
  calc
    contrast (distance s w p) a b c d =
        ∑ i, w i * (sep (s i) a b + sep (s i) c d -
          sep (s i) a c - sep (s i) b d) := by
      simp only [contrast, distance, if_neg hab, if_neg hcd, if_neg hac, if_neg hbd,
        mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    _ = 2 * (quartetWeight s w a c b d - quartetWeight s w a b c d) := by
      simp_rw [hterm]
      simp only [quartetWeight, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]

theorem quartetWeight_nonneg {α ι : Type*} [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b c d : α) :
    0 ≤ quartetWeight s w a b c d := by
  classical
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact hw i
  · exact le_rfl

theorem quartetWeight_pos_iff {α ι : Type*} [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (a b c d : α) :
    0 < quartetWeight s w a b c d ↔ Supported s a b c d := by
  classical
  constructor
  · intro h
    by_contra hn
    have hh (i : ι) : ¬ Displays (s i) a b c d := fun hi => hn ⟨i, hi⟩
    simp [quartetWeight, hh] at h
  · rintro ⟨j, hj⟩
    apply Finset.sum_pos'
    · intro i hi
      split_ifs
      · exact le_of_lt (hw i)
      · exact le_rfl
    · exact ⟨j, Finset.mem_univ j, by simpa [hj] using hw j⟩

theorem contrast_negative_iff {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (hc : ∀ i j, Compatible (s i) (s j))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    contrast (distance s w p) a b c d < 0 ↔ Supported s a b c d := by
  classical
  rw [distance_contrast s w p a b c d hd]
  constructor
  · intro h
    apply (quartetWeight_pos_iff s w hw a b c d).mp
    have hn := quartetWeight_nonneg s w (fun i => le_of_lt (hw i)) a c b d
    linarith
  · intro hs
    obtain ⟨j, hj⟩ := hs
    have hn (i : ι) : ¬ Displays (s i) a c b d :=
      fun hi => hc j i a b c d ⟨hj, hi⟩
    have hz : quartetWeight s w a c b d = 0 := by simp [quartetWeight, hn]
    have hp := (quartetWeight_pos_iff s w hw a b c d).mpr ⟨j, hj⟩
    rw [hz]
    linarith

theorem tests_iff_supported {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (hc : ∀ i j, Compatible (s i) (s j))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    Tests (distance s w p) a b c d ↔ Supported s a b c d := by
  constructor
  · intro h
    apply (contrast_negative_iff s hc w hw p a b c d hd).mp
    dsimp [Tests, contrast] at *
    linarith [h.1]
  · intro hs
    have hd' : FourDistinct a b d c := by unfold FourDistinct at *; aesop
    have hs' : Supported s a b d c := by
      obtain ⟨i, hi⟩ := hs
      exact ⟨i, (displays_swap_right (s i) a b c d).mp hi⟩
    have h1 := (contrast_negative_iff s hc w hw p a b c d hd).mpr hs
    have h2 := (contrast_negative_iff s hc w hw p a b d c hd').mpr hs'
    have hsym := distance_symmetric s w p c d
    dsimp [Tests, contrast] at *
    constructor <;> linarith

theorem represented_of_quartets {α ι : Type*} (U : TreeCode α ι)
    (s : Split α) (hn : Nontrivial s)
    (hp : ∀ a b c d, FourDistinct a b c d →
      Displays s a b c d → Supported U.side a b c d) :
    ∃ i, EquivalentSplit s (U.side i) := by
  apply U.maximal s hn
  intro i a b c d hcross
  have hd := crossing_distinct hcross
  obtain ⟨j, hj⟩ := hp a b c d hd hcross.1
  exact U.compatible j i a b c d ⟨hj, hcross.2⟩

theorem full_tests_iff_same_code {α ι κ : Type*} [DecidableEq α] [Fintype κ]
    (T : TreeCode α ι) (U : TreeCode α κ)
    (w : κ → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ) :
    FullTests T.side (distance U.side w p) ↔ SameCode T.side U.side := by
  constructor
  · intro ht
    have hcompat (i : ι) (j : κ) : Compatible (T.side i) (U.side j) := by
      intro a b c d hc
      have hd := crossing_distinct hc
      obtain ⟨k, hk⟩ := (tests_iff_supported U.side U.compatible w hw p a b c d hd).mp
        (ht a b c d hd ⟨i, hc.1⟩)
      exact U.compatible k j a b c d ⟨hk, hc.2⟩
    exact ⟨fun i => U.maximal (T.side i) (T.proper i) (hcompat i),
      fun j => T.maximal (U.side j) (U.proper j) (fun i => compatible_symm (hcompat i j))⟩
  · rintro ⟨hf, hb⟩ a b c d hd ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hf i
    exact (tests_iff_supported U.side U.compatible w hw p a b c d hd).mpr
      ⟨j, (equivalent_displays hj a b c d).mp hi⟩

theorem cherry_displays {α : Type*} [DecidableEq α] (a b x y : α)
    (hd : FourDistinct a b x y) : Displays (cherrySplit a b) a b x y := by
  unfold FourDistinct at hd
  simp [Displays, cherrySplit, hd.2.1.symm, hd.2.2.1.symm,
    hd.2.2.2.1.symm, hd.2.2.2.2.1.symm]

theorem cherry_display_cases {α : Type*} [DecidableEq α] (a b u v x y : α)
    (hd : FourDistinct u v x y) (hs : Displays (cherrySplit a b) u v x y) :
    SamePair u v a b ∨ SamePair x y a b := by
  unfold FourDistinct at hd
  by_cases hu : u = a ∨ u = b <;> by_cases hv : v = a ∨ v = b <;>
    by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b <;>
    simp [Displays, cherrySplit, hu, hv, hx, hy] at hs
  all_goals unfold SamePair; aesop

theorem tests_swap_left {α : Type*} (D : α → α → ℝ) (hD : SymmetricD D)
    (a b c d : α) : Tests D a b c d ↔ Tests D b a c d := by
  dsimp [Tests]
  rw [hD b a]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem tests_swap_pairs {α : Type*} (D : α → α → ℝ) (hD : SymmetricD D)
    (a b c d : α) : Tests D a b c d ↔ Tests D c d a b := by
  dsimp [Tests]
  rw [hD c a, hD d b, hD c b, hD d a]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem original_tests_profile {α : Type*} [DecidableEq α]
    (D : α → α → ℝ) (hD : SymmetricD D) (a b : α)
    (h : OriginalTests D a b) (u v x y : α) (hd : FourDistinct u v x y)
    (hs : Displays (cherrySplit a b) u v x y) : Tests D u v x y := by
  rcases cherry_display_cases a b u v x y hd hs with hp | hp
  · rcases hp with ⟨he, hf⟩ | ⟨he, hf⟩ <;> subst u <;> subst v
    · exact h x y hd
    · apply (tests_swap_left D hD a b x y).mp
      apply h x y
      unfold FourDistinct at *; aesop
  · rcases hp with ⟨he, hf⟩ | ⟨he, hf⟩ <;> subst x <;> subst y
    · apply (tests_swap_pairs D hD a b u v).mp
      apply h u v
      unfold FourDistinct at *; aesop
    · apply (tests_swap_pairs D hD b a u v).mp
      apply (tests_swap_left D hD a b u v).mp
      apply h u v
      unfold FourDistinct at *; aesop

theorem original_tests_iff_cherry {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b x₀ y₀ : α) (hd₀ : FourDistinct a b x₀ y₀) :
    OriginalTests (distance U.side w p) a b ↔ Cherry U.side a b := by
  constructor
  · intro h
    apply represented_of_quartets U (cherrySplit a b)
    · exact ⟨a, b, x₀, y₀, hd₀, cherry_displays a b x₀ y₀ hd₀⟩
    · intro u v x y hd hs
      apply (tests_iff_supported U.side U.compatible w hw p u v x y hd).mp
      exact original_tests_profile (distance U.side w p) (distance_symmetric U.side w p)
        a b h u v x y hd hs
  · rintro ⟨i, hi⟩ x y hd
    exact (tests_iff_supported U.side U.compatible w hw p a b x y hd).mpr
      ⟨i, (equivalent_displays hi a b x y).mp (cherry_displays a b x y hd)⟩

end CherryTests
