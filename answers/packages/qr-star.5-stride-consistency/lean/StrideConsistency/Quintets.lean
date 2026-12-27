module
public import StrideConsistency.Defs

@[expose] public section
open Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

namespace StrideConsistency

set_option maxRecDepth 8192

set_option maxHeartbeats 1000000 in
theorem qr_table_true (s : Fin 3) (p : Fin 7) (ht : qrTrue s p) :
    ∀ z ∈ qrPairs s, qrUnits p z.2 ≤ qrUnits p z.1 := by
  rcases ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro z _
    simp [qrUnits]
  all_goals decide

set_option maxHeartbeats 1000000 in
theorem qr_table_wrong (s : Fin 3) (p : Fin 7) (hw : qrWrong s p) :
    ∃ z ∈ qrPairs s, qrUnits p z.1 + 5 ≤ qrUnits p z.2 := by
  unfold qrWrong qrTrue at hw
  revert hw
  fin_cases s <;> fin_cases p <;> decide

theorem qr_table_size (s : Fin 3) : (qrPairs s).length ≤ 225 := by
  fin_cases s <;> decide

theorem qr_profile_total (p : Fin 7) : (∑ i : Fin 15, qrUnits p i) = 90 := by
  fin_cases p <;> decide

private theorem trim_zero (l : List QRPair) (f : QRPair → ℝ) (b : QRPair → Bool)
    (hz : ∀ z, b z = false → f z = 0) :
    (l.map f).sum = ((l.filter b).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : b a
    · simp [h, hz a h, ih]
    · simp [h, ih]

theorem qr_forced_cherry (s : Fin 3) (i j : Fin 15)
    (hcase : (i = 3 ∧ j = 12) ∨ (s = 1 ∧ i = 1 ∧ j = 2))
    (w : QRPair → ℝ) (x : Fin 15 → ℝ) (hx : ∀ t, 0 ≤ x t)
    (hs : ∀ t, t ≠ 0 → t ≠ i → t ≠ j → x t = 0) :
    qrCost s w x =
      w (i,j) * max 0 (x j - x i) + w (j,i) * max 0 (x i - x j) +
      w (0,i) * max 0 (x i - x 0) + w (0,j) * max 0 (x j - x 0) := by
  let b := fun z : QRPair => decide (z.1 ≠ z.2 ∧ (z.2 = 0 ∨ z.2 = i ∨ z.2 = j))
  have h : (qrPairs s).filter b = [(i,j),(j,i),(0,i),(0,j)] := by
    dsimp [b]
    rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · fin_cases s <;> decide
    · decide
  unfold qrCost
  rw [trim_zero _ _ b, h]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  · intro z hz
    by_cases he : z.1 = z.2
    · simp [he]
    simp [b, he] at hz
    rw [hs _ hz.1 hz.2.1 hz.2.2, max_eq_left (sub_nonpos.mpr (hx _)), mul_zero]

theorem qr_caterpillar_rival (w : QRPair → ℝ) (x : Fin 15 → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hs : ∀ t, t ≠ 0 → t ≠ 1 → t ≠ 2 → x t = 0) :
    qrCost 0 w x = w (0,1) * max 0 (x 1 - x 0) +
      w (2,1) * max 0 (x 1 - x 2) := by
  let b := fun z : QRPair => decide (z.1 ≠ z.2 ∧ (z.2 = 0 ∨ z.2 = 1 ∨ z.2 = 2))
  have he : (qrPairs 0).filter b = [(0,1),(2,1)] := by
    dsimp [b]
    decide
  unfold qrCost
  rw [trim_zero _ _ b, he]
  · simp
  · intro z hz
    by_cases he : z.1 = z.2
    · simp [he]
    simp [b, he] at hz
    rw [hs _ hz.1 hz.2.1 hz.2.2, max_eq_left (sub_nonpos.mpr (hx _)), mul_zero]

theorem qr_strict_failure (x y z a b : ℝ) (ha : 0 < a) (hb : 1/2 ≤ b) (h : y < z) :
    max 0 (y-x) < a * max 0 (z-y) + a * max 0 (y-z) +
      b * max 0 (y-x) + b * max 0 (z-x) := by
  have hl : max 0 (y-x) ≤ max 0 (z-x) := max_le_max le_rfl (by linarith)
  have hp : 0 < a * max 0 (z-y) := mul_pos ha (lt_max_of_lt_right (by linarith))
  linarith [mul_nonneg ha.le (le_max_left (0:ℝ) (y-z)),
    mul_le_mul_of_nonneg_right hb (le_max_left (0:ℝ) (y-x)),
    mul_le_mul_of_nonneg_right hb (le_max_left (0:ℝ) (z-x))]

theorem qr_rival_sum (x y z b : ℝ) (hb : 1/2 ≤ b) (h : y ≠ z) :
    (max 0 (y-x) + max 0 (y-z)) + (max 0 (z-x) + max 0 (z-y)) <
      2 * (max 0 (z-y) + max 0 (y-z) + b * max 0 (y-x) + b * max 0 (z-x)) := by
  have hu : 0 < max 0 (y-z) + max 0 (z-y) := by
    rcases lt_or_gt_of_ne h with hl | hl
    · exact add_pos_of_nonneg_of_pos (le_max_left _ _) (lt_max_of_lt_right (by linarith))
    · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_right (by linarith)) (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_right hb (le_max_left (0:ℝ) (y-x)),
    mul_le_mul_of_nonneg_right hb (le_max_left (0:ℝ) (z-x))]

theorem qr_upper {s : Fin 3} {p : Fin 7} {w : QRPair → ℝ} {x : Fin 15 → ℝ}
    {A ε : ℝ} (ha : 0 ≤ A) (he : 0 ≤ ε) (ht : qrTrue s p) (hw : qrWeights s w)
    (hm : qrNear p A ε x) : qrCost s w x ≤ 900 * ε := by
  unfold qrCost
  refine (List.sum_le_length_nsmul _ (4 * ε) ?_).trans ?_
  · simp only [List.mem_map]
    rintro _ ⟨z,hz,rfl⟩
    have ht' : (qrUnits p z.2 : ℝ) ≤ qrUnits p z.1 := by
      exact_mod_cast qr_table_true s p ht z hz
    have hm' : max 0 (x z.2 - x z.1) ≤ 2 * ε := by
      refine max_le (by positivity) ?_
      linarith [(abs_le.mp (hm z.1)).1, (abs_le.mp (hm z.2)).2,
        mul_le_mul_of_nonneg_left ht' ha]
    nlinarith [mul_le_mul_of_nonneg_right (hw z hz).2 (le_max_left (0:ℝ) (x z.2 - x z.1))]
  · rw [List.length_map, nsmul_eq_mul]
    have hh : ((qrPairs s).length : ℝ) ≤ 225 := by exact_mod_cast qr_table_size s
    nlinarith

theorem qr_nonnegative {s : Fin 3} {w : QRPair → ℝ} (hw : qrWeights s w)
    (x : Fin 15 → ℝ) : 0 ≤ qrCost s w x := by
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨z,hz,rfl⟩
  exact mul_nonneg (by linarith [(hw z hz).1]) (le_max_left _ _)

theorem qr_lower {s : Fin 3} {p : Fin 7} {w : QRPair → ℝ} {x : Fin 15 → ℝ}
    {A ε : ℝ} (ha : 0 ≤ A) (ht : qrWrong s p) (hw : qrWeights s w)
    (hm : qrNear p A ε x) : (A/18 - 2*ε)/8 ≤ qrCost s w x := by
  obtain ⟨z,hz,h⟩ := qr_table_wrong s p ht
  have hu : (qrUnits p z.1 : ℝ) + 5 ≤ qrUnits p z.2 := by exact_mod_cast h
  unfold qrCost
  refine le_trans ?_ (List.single_le_sum ?_ _ (List.mem_map_of_mem hz))
  · linarith [(abs_le.mp (hm z.1)).2, (abs_le.mp (hm z.2)).1,
      mul_le_mul_of_nonneg_left hu ha, le_max_right (0:ℝ) (x z.2 - x z.1),
      mul_le_mul_of_nonneg_right (hw z hz).1 (le_max_left (0:ℝ) (x z.2 - x z.1))]
  · simp only [List.mem_map]
    rintro _ ⟨v,hv,rfl⟩
    exact mul_nonneg (by linarith [(hw v hv).1]) (le_max_left _ _)

end StrideConsistency
