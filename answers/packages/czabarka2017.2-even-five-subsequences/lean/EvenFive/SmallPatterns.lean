import EvenFive.Load

/-! Bounds at small pattern sizes for the induction on first differences. -/
namespace EvenFive

theorem load_of_le {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) : load k m = k := by
  rcases hm.eq_or_lt with rfl|h
  · exact load_diag hk
  · simp [load,not_le.mpr h]

theorem load_four {K : ℕ} (S : Through K) (hu : 4 ≤ K) (n : ℕ) :
    10/3 ≤ load 4 n ∧ (6 ≤ n → 7/2 ≤ load 4 n) := by
  refine induct_split (P:=fun n => 10/3 ≤ load 4 n ∧ (6 ≤ n → 7/2 ≤ load 4 n))
    (by norm_num [load]) (by norm_num [load]) ?_ n
  intro y x hy hxy hyx _ ih
  rw [add_comm y x]
  by_cases hs : x+y≤4
  · rw [load_of_le (by decide) hs]; norm_num
  have hc : center 4 x y=2 := by rw [center_even 2,load_two (by omega)]
  by_cases hl : x≤4
  · have t := response_lower S (by decide) hu (by omega) hxy hyx 2 4 hc.ge
      (by rw [load_of_le (by decide) hl]; norm_num) (by norm_num) (by norm_num)
    norm_num at t
    constructor
    · have h := scale_min hyx hxy (by decide : 1≤3) (by omega)
      norm_num at h
      linarith
    · intro hn
      rcases (show x=y ∨ 4≤x by omega) with e|e
      · subst y; rw [scale_even (by omega)] at t; linarith
      · have h := scale_min hyx hxy (by decide : 1≤4) e
        norm_num at h
        linarith
  have t := response_lower S (by decide) hu (by omega) hxy hyx 2 (10/3)
    hc.ge ih.1 (by norm_num) (by norm_num)
  have h := scale_min hyx hxy (by decide : 1≤5) (by omega)
  norm_num at t h
  exact ⟨by linarith, fun _ => by linarith⟩

theorem load_five {K : ℕ} (S : Through K) (hu : 5 ≤ K) (n : ℕ) :
    9/2 ≤ load 5 n := by
  refine induct_split (P:=fun n => 9/2 ≤ load 5 n) (by norm_num [load]) (by norm_num [load]) ?_ n
  intro y x hy hxy hyx _ ih
  rw [add_comm y x]
  by_cases hs : x+y≤5
  · rw [load_of_le (by decide) hs]; norm_num
  have hc : center 5 x y = if x=y then 5/2 else meanStep 2 3 x := by
    rw [center_odd 2,load_two (by omega),load_three (by omega)]
    norm_num
  rcases (show x=y ∨ x=y+1 by omega) with e|e
  · subst y
    rw [ite_eq_left rfl] at hc
    have t := response_lower S (by decide) hu (by omega) hxy hyx (5/2) (9/2) hc.ge ih
      (by norm_num) (by norm_num)
    rw [scale_even hy] at t
    linarith
  rw [ite_eq_right (show x≠y by omega)] at hc
  by_cases hl : x≤5
  · have cv : 13/5 ≤ center 5 x y := by
      rw [hc]
      have h : 4≤x := by omega
      interval_cases x <;> norm_num [meanStep]
    have t := response_lower S (by decide) hu (by omega) hxy hyx (13/5) (9/2) cv ih
      (by norm_num) (by norm_num)
    have h := scale_min hyx hxy (by decide : 1≤4) (by omega)
    norm_num at t h
    linarith
  have cv : 5/2 ≤ center 5 x y := by
    rw [hc,meanStep]
    have hp : (6:ℚ) ≤ x := by exact_mod_cast (show 6≤x by omega)
    rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith)]
    linarith
  have t := response_lower S (by decide) hu (by omega) hxy hyx (5/2) (9/2) cv ih
    (by norm_num) (by norm_num)
  have h := scale_min hyx hxy (by decide : 1≤6) (by omega)
  norm_num at t h
  linarith

theorem load_six {K : ℕ} (S : Through K) (hu : 6 ≤ K) (n : ℕ) :
    26/5 ≤ load 6 n := by
  refine induct_split (P:=fun n => 26/5 ≤ load 6 n) (by norm_num [load]) (by norm_num [load]) ?_ n
  intro y x _ hxy hyx _ ih
  rw [add_comm y x]
  by_cases hs : x+y≤6
  · rw [load_of_le (by decide) hs]; norm_num
  have hc : center 6 x y=3 := by rw [center_even 3,load_three (by omega)]
  have t := response_lower S (by decide) hu (by omega) hxy hyx 3 (26/5) hc.ge ih
    (by norm_num) (by norm_num)
  have h := scale_min hyx hxy (by decide : 1≤4) (by omega)
  norm_num at t h
  linarith

end EvenFive
