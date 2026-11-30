module

public import FilteredBinary.Model
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace FilteredBinary

open Filter Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem X_gt_one (q : Coordinates) (hq : Admissible q) : 1 < X q := by
  dsimp [X]
  apply (lt_div_iff₀ (sub_pos.2 hq.2.1)).2
  linarith [hq.1]

theorem Y_gt_one (q : Coordinates) (hq : Admissible q) : 1 < Y q := by
  dsimp [Y]
  apply (lt_div_iff₀ (sub_pos.2 hq.2.2.2.1)).2
  linarith [hq.2.2.1]

theorem h_relation (q : Coordinates) (hq : Admissible q) :
    h q = s q * Y q - r q * X q := by
  have hx : 1 - q.x ≠ 0 := ne_of_gt (sub_pos.2 hq.2.1)
  have hy : 1 - q.y ≠ 0 := ne_of_gt (sub_pos.2 hq.2.2.2.1)
  dsimp [h, s, r, X, Y, leftWeight, rightWeight, crossWeight,
    leftMiddleWeight, rightMiddleWeight]
  field_simp [hx, hy]
  <;> ring

theorem fiberY_at_X (q : Coordinates) (hq : Admissible q) : fiberY q (X q) = Y q := by
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  dsimp [fiberY]
  rw [h_relation q hq]
  field_simp [hs]
  <;> ring

theorem fiber_at_X (q : Coordinates) (hq : Admissible q) : fiber q (X q) = q := by
  have hx : 1 - q.x ≠ 0 := ne_of_gt (sub_pos.2 hq.2.1)
  have hy : 1 - q.y ≠ 0 := ne_of_gt (sub_pos.2 hq.2.2.2.1)
  have hz : X q + 1 ≠ 0 := by linarith [X_gt_one q hq]
  have hw : Y q + 1 ≠ 0 := by linarith [Y_gt_one q hq]
  unfold fiber
  rw [fiberY_at_X q hq]
  ext <;> dsimp [chart, X, Y, r, s, t, leftWeight, rightWeight,
    leftMiddleWeight, rightMiddleWeight, crossWeight] <;> field_simp [hx, hy] <;> ring

/-- Complete polynomial expressions in the Möbius chart. -/
theorem chart_weights (R S T z w : ℝ) (hz : z + 1 ≠ 0) (hw : w + 1 ≠ 0)
    (i : Fin 10) :
    weight (chart R S T z w) i = crossWeight (chart R S T z w) *
      (![T + S*w - R*z, R, 1, 1, R, 1, 1, S, S, T - S*w + R*z] : Fin 10 → ℝ) i := by
  fin_cases i <;> dsimp [weight, leftWeight, rightWeight, leftMiddleWeight,
    rightMiddleWeight, crossWeight, chart] <;> field_simp [hz, hw] <;> ring

theorem original_weights (q : Coordinates) (hq : Admissible q) (i : Fin 10) :
    weight q i = crossWeight q *
      (![t q + h q, r q, 1, 1, r q, 1, 1, s q, s q, t q - h q] : Fin 10 → ℝ) i := by
  have hd : crossWeight q ≠ 0 := ne_of_gt (data_positive q hq).1
  fin_cases i <;> dsimp [weight, r, s, t, h] <;> field_simp [hd] <;> ring

theorem cross_chart_ne_zero (R S T z w : ℝ) (hz : 1 < z) (hw : 1 < w) :
    crossWeight (chart R S T z w) ≠ 0 := by
  have hz0 : z + 1 ≠ 0 := by linarith
  have hw0 : w + 1 ≠ 0 := by linarith
  have heq : crossWeight (chart R S T z w) = 4 / ((z+1)*(w+1)) := by
    dsimp [crossWeight, chart]
    field_simp [hz0, hw0]
    <;> ring
  rw [heq]
  exact div_ne_zero (by norm_num) (mul_ne_zero hz0 hw0)

/-- Every point on the explicit admissible fiber has the same data. -/
theorem observation_fiber (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) :
    coordinateObservation (fiber q z) = coordinateObservation q := by
  have hs : s q ≠ 0 := ne_of_gt (data_positive q hq).2.2
  have hz0 : z + 1 ≠ 0 := by linarith
  have hw0 : fiberY q z + 1 ≠ 0 := by linarith
  have hr : s q * fiberY q z - r q * z = h q := by
    dsimp [fiberY]
    field_simp [hs]
    <;> ring
  have hwts (i : Fin 10) : weight (fiber q z) i =
      crossWeight (fiber q z) * (weight q i / crossWeight q) := by
    rw [original_weights q hq i]
    have hd : crossWeight q ≠ 0 := ne_of_gt (data_positive q hq).1
    rw [mul_div_cancel_left₀ _ hd]
    unfold fiber
    rw [chart_weights _ _ _ _ _ hz0 hw0 i]
    congr 1
    have hleft : t q + s q * fiberY q z - r q * z = t q + h q := by linarith
    have hright : t q - s q * fiberY q z + r q * z = t q - h q := by linarith
    rw [hleft, hright]
  have hd' : crossWeight (fiber q z) ≠ 0 := cross_chart_ne_zero _ _ _ _ _ hz hw
  have hd : crossWeight q ≠ 0 := ne_of_gt (data_positive q hq).1
  funext i
  simp only [coordinateObservation, hwts, ← Finset.mul_sum, ← Finset.sum_div]
  rw [mul_div_mul_left _ _ hd', div_div_div_cancel_right₀ hd]

/-- Dividing by the cross-pair frequency removes ascertainment normalization. -/
theorem observable_ratio (q : Coordinates) (hq : Admissible q) (i : Fin 10) :
    coordinateObservation q i / coordinateObservation q 2 =
      weight q i / crossWeight q := by
  have hn : (∑ j : Fin 10, weight q j) ≠ 0 := ne_of_gt (weight_sum_pos q hq)
  dsimp [coordinateObservation]
  rw [div_div_div_cancel_right₀ hn]
  rfl

theorem data_eq_of_observation_eq (q q' : Coordinates) (hq : Admissible q)
    (hq' : Admissible q') (heq : coordinateObservation q' = coordinateObservation q) :
    r q' = r q ∧ s q' = s q ∧ t q' = t q ∧ h q' = h q := by
  have ratios (i : Fin 10) : weight q' i / crossWeight q' = weight q i / crossWeight q := by
    rw [← observable_ratio q' hq' i, ← observable_ratio q hq i, heq]
  have hL : leftWeight q' / crossWeight q' = leftWeight q / crossWeight q := ratios 0
  have hR : rightWeight q' / crossWeight q' = rightWeight q / crossWeight q := ratios 9
  refine ⟨ratios 1, ratios 7, ?_, ?_⟩
  · calc
      t q' = (leftWeight q' / crossWeight q' + rightWeight q' / crossWeight q') / 2 := by
        dsimp [t]; ring
      _ = (leftWeight q / crossWeight q + rightWeight q / crossWeight q) / 2 := by rw [hL,hR]
      _ = t q := by dsimp [t]; ring
  · calc
      h q' = (leftWeight q' / crossWeight q' - rightWeight q' / crossWeight q') / 2 := by
        dsimp [h]; ring
      _ = (leftWeight q / crossWeight q - rightWeight q / crossWeight q) / 2 := by rw [hL,hR]
      _ = h q := by dsimp [h]; ring

/-- The parameterization describes every strictly interior point in the fiber. -/
theorem exact_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q') :
    coordinateObservation q' = coordinateObservation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY q z ∧ q' = fiber q z := by
  constructor
  · intro heq
    obtain ⟨hr,hs,ht,hh⟩ := data_eq_of_observation_eq q q' hq hq' heq
    have hY : fiberY q (X q') = Y q' := by
      rw [← fiberY_at_X q' hq']
      simp only [fiberY,hr,hs,hh]
    refine ⟨X q',X_gt_one q' hq',?_,?_⟩
    · rw [hY]
      exact Y_gt_one q' hq'
    · calc
        q' = fiber q' (X q') := (fiber_at_X q' hq').symm
        _ = fiber q (X q') := by simp only [fiber, fiberY,hr,hs,ht,hh]
  · rintro ⟨z,hz,hw,rfl⟩
    exact observation_fiber q hq z hz hw

theorem fiber_x_injective (q : Coordinates) {z w : ℝ} (hz : 1 < z) (hw : 1 < w)
    (heq : (fiber q z).x = (fiber q w).x) : z = w := by
  have hz0 : z+1 ≠ 0 := by linarith
  have hw0 : w+1 ≠ 0 := by linarith
  dsimp [fiber, chart] at heq
  have hc := (div_eq_div_iff hz0 hw0).1 heq
  nlinarith [hc]

/-- Strict admissibility persists on an interval of the explicitly parametrized fiber. -/
theorem fiber_interval (q : Coordinates) (hq : Admissible q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - X q| < ε →
      Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z := by
  have hbase := fiber_at_X q hq
  have hz : X q + 1 ≠ 0 := by linarith [X_gt_one q hq]
  have hw : fiberY q (X q) + 1 ≠ 0 := by
    rw [fiberY_at_X q hq]
    linarith [Y_gt_one q hq]
  have hY : ContinuousAt (fiberY q) (X q) := by
    exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      continuousAt_const (ne_of_gt (data_positive q hq).2.2)
  have hfx : ContinuousAt (fun z => (fiber q z).x) (X q) := by
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hz
  have hfy : ContinuousAt (fun z => (fiber q z).y) (X q) := by
    exact (hY.sub continuousAt_const).div (hY.add continuousAt_const) hw
  have hfA : ContinuousAt (fun z => (fiber q z).A) (X q) := by
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) hz
  have hfB : ContinuousAt (fun z => (fiber q z).B) (X q) := by
    exact ((continuousAt_id.mul hY).sub continuousAt_const).div
      ((continuousAt_id.add continuousAt_const).mul (hY.add continuousAt_const)) (mul_ne_zero hz hw)
  have hfC : ContinuousAt (fun z => (fiber q z).C) (X q) := by
    exact (hY.sub continuousAt_const).div (hY.add continuousAt_const) hw
  rcases hq with ⟨hx, hx1, hy, hy1, hA, hB, hC, hc, hu, hv⟩
  have ex : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).x :=
    continuousAt_const.eventually_lt hfx (by simpa only [hbase] using hx)
  have ex1 : ∀ᶠ z in 𝓝 (X q), (fiber q z).x < 1 :=
    hfx.eventually_lt continuousAt_const (by simpa only [hbase] using hx1)
  have ey : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).y :=
    continuousAt_const.eventually_lt hfy (by simpa only [hbase] using hy)
  have ey1 : ∀ᶠ z in 𝓝 (X q), (fiber q z).y < 1 :=
    hfy.eventually_lt continuousAt_const (by simpa only [hbase] using hy1)
  have eA : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).A :=
    continuousAt_const.eventually_lt hfA (by simpa only [hbase] using hA)
  have eB : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).B :=
    continuousAt_const.eventually_lt hfB (by simpa only [hbase] using hB)
  have eC : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).C :=
    continuousAt_const.eventually_lt hfC (by simpa only [hbase] using hC)
  have ec : ∀ᶠ z in 𝓝 (X q), (fiber q z).A * (fiber q z).C < (fiber q z).B :=
    (hfA.mul hfC).eventually_lt hfB (by simpa only [Pi.mul_apply, hbase] using hc)
  have eu : ∀ᶠ z in 𝓝 (X q), (fiber q z).A * (fiber q z).B < (fiber q z).x * (fiber q z).C :=
    (hfA.mul hfB).eventually_lt (hfx.mul hfC) (by simpa only [Pi.mul_apply, hbase] using hu)
  have ev : ∀ᶠ z in 𝓝 (X q), (fiber q z).B * (fiber q z).C < (fiber q z).y * (fiber q z).A :=
    (hfB.mul hfC).eventually_lt (hfy.mul hfA) (by simpa only [Pi.mul_apply, hbase] using hv)
  have ez : ∀ᶠ z in 𝓝 (X q), 1 < z :=
    continuousAt_const.eventually_lt continuousAt_id (X_gt_one q ⟨hx,hx1,hy,hy1,hA,hB,hC,hc,hu,hv⟩)
  have ew : ∀ᶠ z in 𝓝 (X q), 1 < fiberY q z :=
    continuousAt_const.eventually_lt hY (by rw [fiberY_at_X q ⟨hx,hx1,hy,hy1,hA,hB,hC,hc,hu,hv⟩]; exact Y_gt_one q ⟨hx,hx1,hy,hy1,hA,hB,hC,hc,hu,hv⟩)
  have hall : ∀ᶠ z in 𝓝 (X q), Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z := by
    filter_upwards [ex,ex1,ey,ey1,eA,eB,eC,ec,eu,ev,ez,ew] with z hx hx1 hy hy1 hA hB hC hc hu hv hz hw
    exact ⟨⟨hx,hx1,hy,hy1,hA,hB,hC,hc,hu,hv⟩,hz,hw⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hall
  exact ⟨ε,hε,fun z hz => hball (by simpa [Real.dist_eq] using hz)⟩

/-- Every strictly interior double-equal point belongs to an explicit interval of
observationally indistinguishable strictly interior edge parameters. -/
theorem positive_dimensional_fiber (e : Edges) (he : ValidEdges e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - X (coordinates e)| < ε →
      ValidEdges (realize (fiber (coordinates e) z)) ∧
      observation (realize (fiber (coordinates e) z)) = observation e ∧
      (z ≠ X (coordinates e) → realize (fiber (coordinates e) z) ≠ e) := by
  let q := coordinates e
  have hq : Admissible q := coordinates_admissible e he
  obtain ⟨ε,hε,hεz⟩ := fiber_interval q hq
  refine ⟨ε,hε,?_⟩
  intro z hz
  obtain ⟨hqz,hz1,hw⟩ := hεz z hz
  refine ⟨realize_valid _ hqz, ?_, ?_⟩
  · funext i
    rw [observation_formula, coordinates_realize _ hqz,
      congrFun (observation_fiber q hq z hz1 hw) i, observation_formula]
  · intro hne heq
    have hcoord := congrArg coordinates heq
    rw [coordinates_realize _ hqz] at hcoord
    have hx : (fiber q z).x = (fiber q (X q)).x := by
      rw [fiber_at_X q hq]
      exact congrArg Coordinates.x hcoord
    exact hne (fiber_x_injective q hz1 (X_gt_one q hq) hx)

end FilteredBinary
