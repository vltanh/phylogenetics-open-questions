import SpiderPCA.Defs

noncomputable section
namespace SpiderPCA
variable {α : Type*} [eqAlpha : DecidableEq α]

lemma tail_le_sq {r a q : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hqa : q ≤ a) : (max (r-a) 0)^2 ≤ (r-q)^2 := by
  by_cases h : r ≤ a
  · rw [max_eq_right (by linarith : r-a ≤ 0)]
    nlinarith [sq_nonneg (r-q)]
  · rw [max_eq_left (by linarith : 0 ≤ r-a)]
    have hm := mul_nonneg (show 0 ≤ a-q by linarith) (show 0 ≤ 2*r-a-q by linarith)
    nlinarith

lemma tail_le_other {r a q : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hq : 0 ≤ q) : (max (r-a) 0)^2 ≤ (r+q)^2 := by
  by_cases h : r ≤ a
  · rw [max_eq_right (by linarith : r-a ≤ 0)]
    nlinarith [sq_nonneg (r+q)]
  · rw [max_eq_left (by linarith : 0 ≤ r-a)]
    have hm := mul_nonneg ha (show 0 ≤ r-a by linarith)
    nlinarith [sq_nonneg a, sq_nonneg q, mul_nonneg hr hq]

/-- The residual formula is the actual minimum squared spider distance. -/
theorem cross_projection (i j : α) (hij : i ≠ j) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Point α) (hx : 0 ≤ x.radius) :
    (∀ y, CrossMem i j a b y → crossResidual i j a b x ≤ squaredDistance x y) ∧
    ∃ y, CrossMem i j a b y ∧ squaredDistance x y = crossResidual i j a b x := by
  constructor
  · intro y hy
    rcases hy with ⟨hy, hyr, hya⟩ | ⟨hy, hyr, hyb⟩
    · by_cases hxi : x.ray = i
      · simpa [crossResidual, squaredDistance, hy, hxi] using tail_le_sq hx ha hyr hya
      · by_cases hxj : x.ray = j
        · simpa [crossResidual, squaredDistance, hy, hxi, hxj, hij, Ne.symm hij] using tail_le_other hx hb hyr
        · simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_false, squaredDistance, hy]
          nlinarith [sq_nonneg y.radius, mul_nonneg hx hyr]
    · by_cases hxi : x.ray = i
      · have hxy : x.ray ≠ j := by simpa [hxi] using hij
        simpa [crossResidual, squaredDistance, hy, hxi, hxy, hij] using tail_le_other hx ha hyr
      · by_cases hxj : x.ray = j
        · simpa [crossResidual, squaredDistance, hy, hxi, hxj, hij, Ne.symm hij] using tail_le_sq hx hb hyr hyb
        · simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_false, squaredDistance, hy]
          nlinarith [sq_nonneg y.radius, mul_nonneg hx hyr]
  · by_cases hxi : x.ray = i
    · by_cases hxa : x.radius ≤ a
      · refine ⟨⟨i, x.radius⟩, Or.inl ⟨rfl, hx, hxa⟩, ?_⟩
        simp [squaredDistance, crossResidual, hxi, max_eq_right (by linarith : x.radius-a ≤ 0)]
      · refine ⟨⟨i, a⟩, Or.inl ⟨rfl, ha, le_rfl⟩, ?_⟩
        simp [squaredDistance, crossResidual, hxi, max_eq_left (by linarith : 0 ≤ x.radius-a)]
    · by_cases hxj : x.ray = j
      · by_cases hxb : x.radius ≤ b
        · refine ⟨⟨j, x.radius⟩, Or.inr ⟨rfl, hx, hxb⟩, ?_⟩
          simp [squaredDistance, crossResidual, hxi, hxj, hij, Ne.symm hij, max_eq_right (by linarith : x.radius-b ≤ 0)]
        · refine ⟨⟨j, b⟩, Or.inr ⟨rfl, hb, le_rfl⟩, ?_⟩
          simp [squaredDistance, crossResidual, hxi, hxj, hij, Ne.symm hij, max_eq_left (by linarith : 0 ≤ x.radius-b)]
      · refine ⟨⟨i, 0⟩, Or.inl ⟨rfl, le_rfl, ha⟩, ?_⟩
        simp [squaredDistance, crossResidual, hxi, hxj, hij, Ne.symm hij]

lemma penalty_nonneg (D : List (Datum α)) (hD : Valid D) (i : α) (a : ℝ) :
    0 ≤ penalty D i a := by
  apply List.sum_nonneg
  intro z hz
  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
  split_ifs
  · exact mul_nonneg (hD x hx).2 (sq_nonneg _)
  · exact le_rfl

/-- Exact score reduction, including clipping costs. -/
theorem score_decomposition (D : List (Datum α)) (i j : α) (hij : i ≠ j) (a b : ℝ) :
    crossLoss D i j a b = total D - score D i - score D j + penalty D i a + penalty D j b := by
  induction D with
  | nil => simp [crossLoss, total, score, penalty]
  | cons x D ih =>
    by_cases hxi : x.point.ray = i
    · have hxj : x.point.ray ≠ j := by simpa [hxi] using hij
      simp only [crossLoss, total, score, penalty, List.map_cons, List.sum_cons] at *
      simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_true, if_false] at *
      linarith
    · by_cases hxj : x.point.ray = j
      · simp only [crossLoss, total, score, penalty, List.map_cons, List.sum_cons] at *
        simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_true, if_false] at *
        linarith
      · simp only [crossLoss, total, score, penalty, List.map_cons, List.sum_cons] at *
        simp only [crossResidual, hxi, hxj, hij, Ne.symm hij, if_true, if_false] at *
        linarith

lemma penalty_zero_iff (D : List (Datum α)) (hD : Valid D) (i : α) (a : ℝ) :
    penalty D i a = 0 ↔ Capped D i a := by
  induction D with
  | nil => simp [penalty, Capped]
  | cons x D ih =>
    have hx := hD x (by simp)
    have ht : Valid D := fun y hy => hD y (by simp [hy])
    have ih' := ih ht
    have hp := penalty_nonneg D ht i a
    by_cases hr : x.point.ray = i
    · have ht0 : 0 ≤ x.weight * (max (x.point.radius-a) 0)^2 := mul_nonneg hx.2 (sq_nonneg _)
      have hterm : x.weight * (max (x.point.radius-a) 0)^2 = 0 ↔
          (0 < x.weight → x.point.radius ≤ a) := by
        constructor
        · intro h hw
          have hh : (max (x.point.radius-a) 0)^2 = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hw)
          have hm : max (x.point.radius-a) 0 = 0 :=
            (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hh
          have := le_max_left (x.point.radius-a) 0
          linarith
        · intro h
          by_cases hw : x.weight = 0
          · simp [hw]
          · have hwa : x.point.radius ≤ a := h (lt_of_le_of_ne hx.2 (Ne.symm hw))
            simp [max_eq_right (by linarith : x.point.radius-a ≤ 0)]
      simp only [penalty, List.map_cons, List.sum_cons, hr, if_true] at ⊢
      change x.weight * (max (x.point.radius-a) 0)^2 + penalty D i a = 0 ↔ _
      rw [add_eq_zero_iff_of_nonneg ht0 hp, hterm, ih']
      simp [Capped, hr]
    · change (if x.point.ray = i then x.weight * (max (x.point.radius-a) 0)^2 else 0) +
        penalty D i a = 0 ↔ Capped (x::D) i a
      rw [if_neg hr, zero_add, ih']
      simp [Capped, hr]

/-- The root-free, same-ray alternative cannot use a second ray's score. -/
theorem within_lower_bound (D : List (Datum α)) (hD : Valid D) (i : α)
    (a b : ℝ) (ha : 0 ≤ a) : total D - score D i ≤ withinLoss D i a b := by
  induction D with
  | nil => simp [total, score, withinLoss]
  | cons x D ih =>
    have hx := hD x (by simp)
    have ht : Valid D := fun y hy => hD y (by simp [hy])
    have hi := ih ht
    by_cases hr : x.point.ray = i
    · have hn : 0 ≤ x.weight * (max (a-x.point.radius) 0 + max (x.point.radius-b) 0)^2 :=
        mul_nonneg hx.2 (sq_nonneg _)
      simp only [total, score, withinLoss, List.map_cons, List.sum_cons] at *
      simp only [withinResidual, hr, if_true] at *
      linarith
    · have hsq : x.point.radius^2 ≤ (x.point.radius+a)^2 := by
        nlinarith [sq_nonneg a, mul_nonneg hx.1 ha]
      have hm := mul_le_mul_of_nonneg_left hsq hx.2
      simp only [total, score, withinLoss, List.map_cons, List.sum_cons] at *
      simp only [withinResidual, hr, if_false] at *
      linarith

/-- All endpoint extensions beyond the weighted support have identical loss. -/
theorem capped_loss (D : List (Datum α)) (hD : Valid D) (i j : α) (hij : i ≠ j)
    (a b : ℝ) (ha : Capped D i a) (hb : Capped D j b) :
    crossLoss D i j a b = total D - score D i - score D j := by
  rw [score_decomposition D i j hij, (penalty_zero_iff D hD i a).mpr ha,
    (penalty_zero_iff D hD j b).mpr hb]
  ring

/-- Sharp equality condition for the pair's ideal loss. -/
theorem loss_equality_iff (D : List (Datum α)) (hD : Valid D) (i j : α)
    (hij : i ≠ j) (a b : ℝ) :
    crossLoss D i j a b = total D - score D i - score D j ↔
      Capped D i a ∧ Capped D j b := by
  rw [score_decomposition D i j hij]
  have hi := penalty_nonneg D hD i a
  have hj := penalty_nonneg D hD j b
  constructor
  · intro h
    constructor
    · apply (penalty_zero_iff D hD i a).mp
      linarith
    · apply (penalty_zero_iff D hD j b).mp
      linarith
  · rintro ⟨ha, hb⟩
    rw [(penalty_zero_iff D hD i a).mpr ha, (penalty_zero_iff D hD j b).mpr hb]
    ring

end SpiderPCA
