import PIPLength.Defs

namespace PIPLength

noncomputable section

theorem Alignment.lengths_le_columns {α β : Type*} {x : List α} {y : List β}
    (a : Alignment α β x y) : x.length ≤ a.columns ∧ y.length ≤ a.columns := by
  induction a with
  | nil => simp [Alignment.columns]
  | pair a b t ih => simp only [List.length_cons, Alignment.columns]; omega
  | left a t ih => simp only [List.length_cons, Alignment.columns]; omega
  | right b t ih => simp only [List.length_cons, Alignment.columns]; omega

theorem Alignment.raw_nonneg {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) {x : List α} {y : List β}
    (a : Alignment α β x y) : 0 ≤ a.raw w := by
  induction a with
  | nil => simp [Alignment.raw]
  | pair a b t ih => exact mul_nonneg (hw.1 a b) ih
  | left a t ih => exact mul_nonneg (hw.2.1 a) ih
  | right b t ih => exact mul_nonneg (hw.2.2 b) ih

theorem rawBest_nonneg {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (x : List α) (y : List β) :
    0 ≤ rawBest w x y := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => simp [rawBest]
    | cons b y ih =>
      simpa only [rawBest] using mul_nonneg (hw.2.2 b) ih
  | cons a x ih =>
    cases y with
    | nil => simpa only [rawBest] using mul_nonneg (hw.2.1 a) (ih [])
    | cons b y =>
      simp only [rawBest]
      exact le_trans (mul_nonneg (hw.1 a b) (ih y)) (le_max_left _ _)

theorem Alignment.raw_le_best {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) {x : List α} {y : List β}
    (a : Alignment α β x y) : a.raw w ≤ rawBest w x y := by
  induction a with
  | nil => simp [Alignment.raw, rawBest]
  | pair a b t ih =>
    simp only [Alignment.raw, rawBest]
    exact le_trans (mul_le_mul_of_nonneg_left ih (hw.1 a b)) (le_max_left _ _)
  | @left x y a t ih =>
    cases y with
    | nil =>
      simpa only [Alignment.raw, rawBest] using
        mul_le_mul_of_nonneg_left ih (hw.2.1 a)
    | cons b y =>
      simp only [Alignment.raw, rawBest]
      exact le_trans (mul_le_mul_of_nonneg_left ih (hw.2.1 a))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  | @right x y b t ih =>
    cases x with
    | nil =>
      simpa only [Alignment.raw, rawBest] using
        mul_le_mul_of_nonneg_left ih (hw.2.2 b)
    | cons a x =>
      simp only [Alignment.raw, rawBest]
      exact le_trans (mul_le_mul_of_nonneg_left ih (hw.2.2 b))
        (le_trans (le_max_right _ _) (le_max_right _ _))

theorem rawBest_attained {α β : Type*} (w : Weights α β)
    (x : List α) (y : List β) :
    ∃ a : Alignment α β x y, a.raw w = rawBest w x y := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => exact ⟨Alignment.nil, by simp [Alignment.raw, rawBest]⟩
    | cons b y ih =>
      rcases ih with ⟨a, ha⟩
      exact ⟨Alignment.right b a, by simpa only [Alignment.raw, rawBest, ha]⟩
  | cons a x ih =>
    induction y with
    | nil =>
      rcases ih [] with ⟨p, hp⟩
      exact ⟨Alignment.left a p, by simpa only [Alignment.raw, rawBest, hp]⟩
    | cons b y ihy =>
      rcases ih y with ⟨pm, hm⟩
      rcases ih (b :: y) with ⟨pl, hl⟩
      rcases ihy with ⟨pr, hr⟩
      let M := w.pair a b * rawBest w x y
      let L := w.left a * rawBest w x (b :: y)
      let V := w.right b * rawBest w (a :: x) y
      by_cases hmv : max L V ≤ M
      · refine ⟨Alignment.pair a b pm, ?_⟩
        simp only [Alignment.raw, rawBest]
        change w.pair a b * pm.raw w = max M (max L V)
        rw [hm, max_eq_left hmv]
      · have hmv' : M ≤ max L V := le_of_lt (lt_of_not_ge hmv)
        by_cases hlv : V ≤ L
        · refine ⟨Alignment.left a pl, ?_⟩
          simp only [Alignment.raw, rawBest]
          change w.left a * pl.raw w = max M (max L V)
          rw [hl, max_eq_right hmv', max_eq_left hlv]
        · have hlv' : L ≤ V := le_of_lt (lt_of_not_ge hlv)
          refine ⟨Alignment.right b pr, ?_⟩
          simp only [Alignment.raw, rawBest]
          change w.right b * pr.raw w = max M (max L V)
          rw [hr, max_eq_right hmv', max_eq_right hlv']

theorem rawBest_exact {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (x : List α) (y : List β) :
    IsGreatest {v : ℝ | ∃ a : Alignment α β x y, a.raw w = v} (rawBest w x y) := by
  constructor
  · exact rawBest_attained w x y
  · rintro v ⟨a, rfl⟩
    exact a.raw_le_best w hw

theorem Alignment.suffix_bound {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) {x : List α} {y : List β}
    (a : Alignment α β x y) (k : ℕ) : a.suffixScore w k ≤ suffixBound w x y k := by
  have hlen : max x.length y.length ≤ a.columns :=
    max_le a.lengths_le_columns.1 a.lengths_le_columns.2
  have hfac : ((k + max x.length y.length).factorial : ℝ) ≤
      ((k + a.columns).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  unfold Alignment.suffixScore suffixBound
  calc
    a.raw w * (k.factorial : ℝ) / ((k + a.columns).factorial : ℝ) ≤
        rawBest w x y * (k.factorial : ℝ) / ((k + a.columns).factorial : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (a.raw_le_best w hw) (by positivity)) (by positivity)
    _ ≤ rawBest w x y * (k.factorial : ℝ) /
        ((k + max x.length y.length).factorial : ℝ) := by
      exact div_le_div_of_nonneg_left
        (mul_nonneg (rawBest_nonneg w hw x y) (by positivity)) (by positivity) hfac

theorem factorial_step (w p : ℝ) (k r : ℕ) :
    w * p * (k.factorial : ℝ) / ((k + (r + 1)).factorial : ℝ) =
      w / ((k + 1 : ℕ) : ℝ) *
        (p * ((k + 1).factorial : ℝ) / ((k + 1 + r).factorial : ℝ)) := by
  have he : k + 1 + r = k + (r + 1) := by omega
  have hf : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    simp [Nat.factorial_succ, Nat.cast_mul]
  have hkn : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hfd : (((k + (r + 1)).factorial : ℝ)) ≠ 0 := by positivity
  rw [he, hf]
  field_simp [hkn, hfd] <;> ring

theorem pair_suffix_step {α β : Type*} (w : Weights α β)
    {x : List α} {y : List β} (a : α) (b : β) (t : Alignment α β x y) (k : ℕ) :
    (Alignment.pair a b t).suffixScore w k =
      w.pair a b / ((k + 1 : ℕ) : ℝ) * t.suffixScore w (k + 1) := by
  exact factorial_step (w.pair a b) (t.raw w) k t.columns

theorem left_suffix_step {α β : Type*} (w : Weights α β)
    {x : List α} {y : List β} (a : α) (t : Alignment α β x y) (k : ℕ) :
    (Alignment.left a t).suffixScore w k =
      w.left a / ((k + 1 : ℕ) : ℝ) * t.suffixScore w (k + 1) := by
  exact factorial_step (w.left a) (t.raw w) k t.columns

theorem right_suffix_step {α β : Type*} (w : Weights α β)
    {x : List α} {y : List β} (b : β) (t : Alignment α β x y) (k : ℕ) :
    (Alignment.right b t).suffixScore w k =
      w.right b / ((k + 1 : ℕ) : ℝ) * t.suffixScore w (k + 1) := by
  exact factorial_step (w.right b) (t.raw w) k t.columns

theorem frontier_covers_all_longer {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) :
    ∀ (h k : ℕ) (x : List α) (y : List β) (a : Alignment α β x y),
      h < a.columns → a.suffixScore w k ≤ frontierUpper w h k x y := by
  intro h
  induction h with
  | zero =>
    intro k x y a hlen
    cases a with
    | nil => simp [Alignment.columns] at hlen
    | pair a b t =>
      simpa only [frontierUpper, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
        if_false] using (Alignment.pair a b t).suffix_bound w hw k
    | left a t =>
      simpa only [frontierUpper, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
        if_false] using (Alignment.left a t).suffix_bound w hw k
    | right b t =>
      simpa only [frontierUpper, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
        if_false] using (Alignment.right b t).suffix_bound w hw k
  | succ h ih =>
    intro k x y a hlen
    cases a with
    | nil => simp [Alignment.columns] at hlen
    | @pair x y a b t =>
      have ht : h < t.columns := by simp only [Alignment.columns] at hlen; omega
      rw [pair_suffix_step]
      simp only [frontierUpper]
      exact le_trans (mul_le_mul_of_nonneg_left (ih (k + 1) x y t ht)
        (div_nonneg (hw.1 a b) (by positivity))) (le_max_left _ _)
    | @left x y a t =>
      have ht : h < t.columns := by simp only [Alignment.columns] at hlen; omega
      rw [left_suffix_step]
      have hb := mul_le_mul_of_nonneg_left (ih (k + 1) x y t ht)
        (div_nonneg (hw.2.1 a) (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity))
      cases y with
      | nil => simpa only [frontierUpper] using hb
      | cons b y =>
        simp only [frontierUpper]
        exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))
    | @right x y b t =>
      have ht : h < t.columns := by simp only [Alignment.columns] at hlen; omega
      rw [right_suffix_step]
      have hb := mul_le_mul_of_nonneg_left (ih (k + 1) x y t ht)
        (div_nonneg (hw.2.2 b) (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity))
      cases x with
      | nil => simpa only [frontierUpper] using hb
      | cons a x =>
        simp only [frontierUpper]
        exact le_trans hb (le_trans (le_max_right _ _) (le_max_right _ _))

theorem global_stopping_certificate {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (h k : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : frontierUpper w h k x y ≤ B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w k ≤ B := by
  intro a ha
  exact le_trans (frontier_covers_all_longer w hw h k x y a ha) hcert

theorem strict_stopping_certificate {α β : Type*} (w : Weights α β)
    (hw : NonnegativeWeights w) (h k : ℕ) (x : List α) (y : List β) (B : ℝ)
    (hcert : frontierUpper w h k x y < B) :
    ∀ a : Alignment α β x y, h < a.columns → a.suffixScore w k < B := by
  intro a ha
  exact lt_of_le_of_lt (frontier_covers_all_longer w hw h k x y a ha) hcert

end
end PIPLength
