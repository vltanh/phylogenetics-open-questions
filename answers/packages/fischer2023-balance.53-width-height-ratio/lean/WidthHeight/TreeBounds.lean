module

public import WidthHeight.Defs
import all WidthHeight.Defs

public noncomputable section
namespace WidthHeight

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp only [Tree.size]; omega

theorem Tree.height_lt_size (t : Tree) : t.height < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
      simp only [Tree.size, Tree.height, Nat.max_def]
      split <;> omega

theorem Tree.size_le_height_power (t : Tree) : t.size ≤ 2^t.height := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
      have hpL : 2^l.height ≤ 2^(max l.height r.height) :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have hpR : 2^r.height ≤ 2^(max l.height r.height) :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      simp only [Tree.size, Tree.height, pow_add]
      omega

theorem Tree.height_pos (t : Tree) (ht : 2 ≤ t.size) : 0 < t.height := by
  cases t <;> simp [Tree.size, Tree.height] at *

theorem Tree.level_le_size (t : Tree) (d : ℕ) : t.level d ≤ t.size := by
  induction t generalizing d with
  | leaf => cases d <;> simp [Tree.level, Tree.size]
  | fork l r hl hr =>
      cases d with
      | zero => simpa [Tree.level] using Nat.succ_le_of_lt (Tree.size_pos (.fork l r))
      | succ d => exact Nat.add_le_add (hl d) (hr d)

theorem Tree.width_le_size (t : Tree) : t.width ≤ t.size := by
  apply Finset.sup_le
  intro d _
  exact t.level_le_size d

theorem Tree.width_ge_two (t : Tree) (ht : 2 ≤ t.size) : 2 ≤ t.width := by
  have hp := t.height_pos ht
  have hm : t.level 1 ≤ t.width :=
    Finset.le_sup (f := t.level) (Finset.mem_range.mpr (show 1 < t.height+1 by omega))
  cases t with
  | leaf => simp [Tree.size] at ht
  | fork l r => simpa [Tree.level] using hm

theorem Tree.level_even (t : Tree) (d : ℕ) : ∃ k, t.level (d+1) = 2*k := by
  induction d generalizing t with
  | zero =>
      cases t with
      | leaf => exact ⟨0, rfl⟩
      | fork l r => exact ⟨1, by simp [Tree.level]⟩
  | succ d ih =>
      cases t with
      | leaf => exact ⟨0, rfl⟩
      | fork l r =>
          obtain ⟨a, ha⟩ := ih l
          obtain ⟨b, hb⟩ := ih r
          exact ⟨a+b, by simp [Tree.level, ha, hb, Nat.mul_add]⟩

theorem Tree.width_supported (t : Tree) (ht : 2 ≤ t.size) :
    ∃ c ∈ Finset.Icc 1 (t.size/2), t.width = 2*c := by
  have hwidth := t.width_ge_two ht
  have hn : (Finset.range (t.height+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup _ hn t.level
  change t.width = t.level d at hd
  cases d with
  | zero =>
      simp only [Tree.level] at hd
      omega
  | succ d =>
      obtain ⟨c, hc⟩ := t.level_even d
      have hb := t.width_le_size
      exact ⟨c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hd.trans hc⟩

/-- The sum of the levels up to any depth containing the tree counts every vertex. -/
theorem Tree.sum_levels (t : Tree) (h : ℕ) (hh : t.height ≤ h) :
    (∑ d ∈ Finset.range (h+1), t.level d) = 2*t.size-1 := by
  induction t generalizing h with
  | leaf =>
      rw [Finset.sum_range_succ']
      simp [Tree.level, Tree.size]
  | fork l r hl hr =>
      have hLp := l.size_pos
      have hRp := r.size_pos
      cases h with
      | zero => simp [Tree.height] at hh
      | succ h =>
          have hmax : max l.height r.height ≤ h := by
            simp only [Tree.height] at hh
            omega
          rw [Finset.sum_range_succ']
          simp only [Tree.level, Tree.size, Finset.sum_add_distrib]
          rw [hl h (le_trans (le_max_left _ _) hmax), hr h (le_trans (le_max_right _ _) hmax)]
          omega

theorem Tree.vertices_le_levels_times_width (t : Tree) :
    2*t.size-1 ≤ (t.height+1)*t.width := by
  rw [← t.sum_levels t.height le_rfl]
  calc
    _ ≤ ∑ _ ∈ Finset.range (t.height+1), t.width := by
      apply Finset.sum_le_sum
      intro d hd
      exact Finset.le_sup hd
    _ = _ := by simp

theorem deterministic_bound (t : Tree) (ht : 2 ≤ t.size) :
    t.ratio ≤ 2*(t.width : ℝ)^2 / (2*(t.size : ℝ)-1) := by
  have hz : (0:ℝ) < 2*(t.size : ℝ)-1 := by
    have hh : (2:ℝ) ≤ t.size := by exact_mod_cast ht
    linarith
  have hp := t.height_pos ht
  have hH : (0:ℝ) < t.height := by exact_mod_cast hp
  have hm : 2*t.size-1 ≤ 2*t.height*t.width := by
    refine t.vertices_le_levels_times_width.trans ?_
    exact Nat.mul_le_mul_right _ (by omega)
  have hM : 2*(t.size : ℝ)-1 ≤ 2*(t.height : ℝ)*(t.width : ℝ) := by
    have hs : 1 ≤ 2*t.size := by omega
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).2 hm
  unfold Tree.ratio
  apply (div_le_div_iff₀ hH hz).2
  have h := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) t.width)
  nlinarith only [h]

theorem ratio_deviation (W H w d : ℝ) (hH : 0 < H) (hd : d ≠ 0) :
    |W/H - w/d| ≤ (|W-w| + |w/d| * |H-d|) / H := by
  have hsplit : W/H - w/d = ((W-w)+(w/d)*(d-H))/H := by
    field_simp [hH.ne', hd]
    ring
  rw [hsplit, abs_div, abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  calc
    |(W-w) + (w/d)*(d-H)| ≤ |W-w| + |(w/d)*(d-H)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_sub_comm d H]

end WidthHeight
