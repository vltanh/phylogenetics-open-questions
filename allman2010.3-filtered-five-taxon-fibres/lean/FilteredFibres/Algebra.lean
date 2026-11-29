module

public import FilteredFibres.Coordinates

@[expose] public section

namespace FilteredFibres

theorem normalized_amplitudes (q : Coords) (hc : cross q ≠ 0) (i : Fin 5) :
    amplitude q i / cross q =
      ![(data q).H + (data q).D, (data q).R, 1, (data q).S,
        (data q).H - (data q).D] i := by
  fin_cases i
  · change amplitude q 0 / cross q =
      (amplitude q 0 + amplitude q 4) / (2 * cross q) +
        (amplitude q 0 - amplitude q 4) / (2 * cross q)
    field_simp [hc]
    ring
  · rfl
  · change cross q / cross q = 1
    exact div_self hc
  · rfl
  · change amplitude q 4 / cross q =
      (amplitude q 0 + amplitude q 4) / (2 * cross q) -
        (amplitude q 0 - amplitude q 4) / (2 * cross q)
    field_simp [hc]
    ring

theorem data_relation (q : Coords) (hx : 1 - q.X ≠ 0) (hy : 1 - q.Y ≠ 0) :
    (data q).D = (data q).S * V q - (data q).R * U q := by
  simp only [data, amplitude, cross, U, V, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.head_cons]
  field_simp
  ring

theorem data_H_identity (q : Coords) (hx : 1 - q.X ≠ 0) (hy : 1 - q.Y ≠ 0) :
    (data q).H = U q * V q - 4 * q.C / cross q := by
  dsimp [data, amplitude, cross, U, V]
  field_simp
  ring

theorem lineV_data {q : Coords} (hq : Admissible q) :
    lineV (data q) (U q) = V q := by
  have hx := ne_of_gt (sub_pos.mpr hq.2.1)
  have hy := ne_of_gt (sub_pos.mpr hq.2.2.2.1)
  have hs := ne_of_gt (data_S_pos hq)
  unfold lineV
  rw [data_relation q hx hy]
  field_simp
  ring

theorem fibre_inverse {q : Coords} (hq : Admissible q) :
    fibre (data q) (U q) = q := by
  have hx := ne_of_gt (sub_pos.mpr hq.2.1)
  have hy := ne_of_gt (sub_pos.mpr hq.2.2.2.1)
  unfold fibre
  rw [lineV_data hq]
  cases q
  simp only [chart, Coords.mk.injEq]
  dsimp [U, V, data, amplitude, cross] at *
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem data_chart (b : Data) (t w : ℝ) (ht : t + 1 ≠ 0) (hw : w + 1 ≠ 0) :
    data (chart b t w) = ⟨b.R, b.S, b.S * w - b.R * t, b.H⟩ := by
  have hX : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  have hY : 1 - (w - 1) / (w + 1) = 2 / (w + 1) := by field_simp; ring
  simp only [data, chart, amplitude, cross, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Data.mk.injEq]
  rw [hX, hY]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem data_fibre (b : Data) (t : ℝ) (hs : b.S ≠ 0)
    (ht : t + 1 ≠ 0) (hw : lineV b t + 1 ≠ 0) : data (fibre b t) = b := by
  rw [fibre, data_chart b t (lineV b t) ht hw]
  cases b
  simp only [Data.mk.injEq, true_and, and_true]
  dsimp [lineV] at *
  field_simp
  ring

theorem U_chart (b : Data) (t w : ℝ) (ht : t + 1 ≠ 0) : U (chart b t w) = t := by
  simp only [U, chart]
  have hh : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  rw [hh]
  field_simp
  ring

theorem U_fibre (b : Data) (t : ℝ) (ht : t + 1 ≠ 0) : U (fibre b t) = t :=
  U_chart b t (lineV b t) ht

/-- All symmetric interior parameters in one observation fibre are explicitly parametrized. -/
theorem all_data_fibres {q r : Coords} (hq : Admissible q) (hr : Admissible r)
    (heq : data q = data r) : r = fibre (data q) (U r) := by
  rw [heq, fibre_inverse hr]

end FilteredFibres
