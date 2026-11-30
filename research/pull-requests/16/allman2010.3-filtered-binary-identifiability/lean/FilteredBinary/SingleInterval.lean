module

public import FilteredBinary.SingleFiber

@[expose] public section

namespace FilteredBinary.Single

open Filter Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem interior_interval (q : Coordinates) (hq : Admissible q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z-X q| < ε →
      Interior (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z := by
  have hbase := fiber_at_X q hq
  have hz : X q+1 ≠ 0 := by linarith [X_gt_one q hq]
  have hw : fiberY q (X q)+1 ≠ 0 := by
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
    exact ((((continuousAt_id.mul hY).sub continuousAt_const).add
      (continuousAt_const.mul continuousAt_id)).sub continuousAt_const).div
        ((continuousAt_id.add continuousAt_const).mul (hY.add continuousAt_const))
        (mul_ne_zero hz hw)
  have hfE : ContinuousAt (fun z => (fiber q z).E) (X q) := by
    exact ((((continuousAt_id.mul hY).sub continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id)).add continuousAt_const).div
        ((continuousAt_id.add continuousAt_const).mul (hY.add continuousAt_const))
        (mul_ne_zero hz hw)
  have hfC : ContinuousAt (fun z => (fiber q z).C) (X q) := by
    exact ((hY.sub continuousAt_const).add continuousAt_const).div
      (hY.add continuousAt_const) hw
  have hfF : ContinuousAt (fun z => (fiber q z).F) (X q) := by
    exact ((hY.sub continuousAt_const).sub continuousAt_const).div
      (hY.add continuousAt_const) hw
  have ex : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).x :=
    continuousAt_const.eventually_lt hfx (by simpa only [hbase] using hq.1.x_pos)
  have ex1 : ∀ᶠ z in 𝓝 (X q), (fiber q z).x < 1 :=
    hfx.eventually_lt continuousAt_const (by simpa only [hbase] using hq.1.x_lt_one)
  have ey : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).y :=
    continuousAt_const.eventually_lt hfy (by simpa only [hbase] using hq.1.y_pos)
  have ey1 : ∀ᶠ z in 𝓝 (X q), (fiber q z).y < 1 :=
    hfy.eventually_lt continuousAt_const (by simpa only [hbase] using hq.1.y_lt_one)
  have eA : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).A :=
    continuousAt_const.eventually_lt hfA (by simpa only [hbase] using hq.1.A_pos)
  have eB : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).B :=
    continuousAt_const.eventually_lt hfB (by simpa only [hbase] using hq.1.B_pos)
  have eE : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).E :=
    continuousAt_const.eventually_lt hfE (by simpa only [hbase] using hq.1.E_pos)
  have eC : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).C :=
    continuousAt_const.eventually_lt hfC (by simpa only [hbase] using hq.1.C_pos)
  have eF : ∀ᶠ z in 𝓝 (X q), 0 < (fiber q z).F :=
    continuousAt_const.eventually_lt hfF (by simpa only [hbase] using hq.1.F_pos)
  have ec : ∀ᶠ z in 𝓝 (X q), (fiber q z).A*(fiber q z).C < (fiber q z).B :=
    (hfA.mul hfC).eventually_lt hfB (by simpa only [Pi.mul_apply,hbase] using hq.1.c_lt)
  have eu : ∀ᶠ z in 𝓝 (X q), (fiber q z).A*(fiber q z).B < (fiber q z).x*(fiber q z).C :=
    (hfA.mul hfB).eventually_lt (hfx.mul hfC) (by simpa only [Pi.mul_apply,hbase] using hq.1.u_lt)
  have ev : ∀ᶠ z in 𝓝 (X q), (fiber q z).B*(fiber q z).F < (fiber q z).y*(fiber q z).A :=
    (hfB.mul hfF).eventually_lt (hfy.mul hfA) (by simpa only [Pi.mul_apply,hbase] using hq.1.v_lt)
  have ed : ∀ᶠ z in 𝓝 (X q), (fiber q z).y*(fiber q z).C < (fiber q z).F :=
    (hfy.mul hfC).eventually_lt hfF (by simpa only [Pi.mul_apply,hbase] using hq.1.d_lt)
  have ee : ∀ᶠ z in 𝓝 (X q), (fiber q z).y*(fiber q z).F < (fiber q z).C :=
    (hfy.mul hfF).eventually_lt hfC (by simpa only [Pi.mul_apply,hbase] using hq.1.e_lt)
  have ez : ∀ᶠ z in 𝓝 (X q), 1 < z :=
    continuousAt_const.eventually_lt continuousAt_id (X_gt_one q hq)
  have ew : ∀ᶠ z in 𝓝 (X q), 1 < fiberY q z :=
    continuousAt_const.eventually_lt hY (by rw [fiberY_at_X q hq]; exact Y_gt_one q hq)
  have hall : ∀ᶠ z in 𝓝 (X q), Interior (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z := by
    filter_upwards [ex,ex1,ey,ey1,eA,eB,eE,eC,eF,ec,eu,ev,ed,ee,ez,ew]
      with z hx hx1 hy hy1 hA hB hE hC hF hc hu hv hd he hz hw
    exact ⟨⟨hx,hx1,hy,hy1,hA,hB,hE,hC,hF,hc,hu,hv,hd,he⟩,hz,hw⟩
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.1 hall
  exact ⟨ε,hε,fun z hz => hball (by simpa [Real.dist_eq] using hz)⟩

theorem fiber_interval (q : Coordinates) (hq : Admissible q) (hd : determinant q=0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z-X q| < ε →
      Admissible (fiber q z) ∧ 1 < z ∧ 1 < fiberY q z := by
  obtain ⟨ε,hε,hlocal⟩ := interior_interval q hq
  refine ⟨ε,hε,?_⟩
  intro z hz
  obtain ⟨hi,hz1,hw⟩ := hlocal z hz
  exact ⟨⟨hi,degenerate_compatible q hq hd z hz1 hw⟩,hz1,hw⟩

theorem positive_dimensional_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a=p.b) (hd : determinant (coordinates p)=0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z-X (coordinates p)| < ε →
      ValidGenericEdges (realize (fiber (coordinates p) z)) ∧
      genericObservation (realize (fiber (coordinates p) z))=genericObservation p ∧
      (z ≠ X (coordinates p) → realize (fiber (coordinates p) z) ≠ p) := by
  let q := coordinates p
  have hq : Admissible q := coordinates_admissible p hp
  obtain ⟨ε,hε,hεz⟩ := fiber_interval q hq hd
  refine ⟨ε,hε,?_⟩
  intro z hz
  obtain ⟨hqz,hz1,hw⟩ := hεz z hz
  refine ⟨realize_valid _ hqz.1,?_,?_⟩
  · funext i
    rw [observation_formula _ (realize_left_equal _) i,coordinates_realize _ hqz,
      congrFun (observation_fiber q hq z hz1 hw) i,observation_formula p hl i]
  · intro hne heq
    have hcoord := congrArg coordinates heq
    rw [coordinates_realize _ hqz] at hcoord
    have hx : (fiber q z).x=(fiber q (X q)).x := by
      rw [fiber_at_X q hq]
      exact congrArg Coordinates.x hcoord
    exact hne (fiber_x_injective q hz1 (X_gt_one q hq) hx)

end FilteredBinary.Single
