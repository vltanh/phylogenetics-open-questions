module

public import FilteredFibres.Observations
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace FilteredFibres

open Filter
open scoped Topology

theorem eventually_fibre_domain (b : Data) (t : ℝ) (hd : FibreDomain b t) :
    ∀ᶠ s in 𝓝 t, FibreDomain b s := by
  rcases hd with ⟨ht, hw, hq⟩
  have ht0 : t + 1 ≠ 0 := ne_of_gt (by linarith)
  have hw0 : lineV b t + 1 ≠ 0 := ne_of_gt (by linarith)
  have cw : Continuous (lineV b) := by
    unfold lineV
    exact (continuous_const.add (continuous_const.mul continuous_id)).div_const _
  have cX : ContinuousAt (fun s => (fibre b s).X) t := by
    exact (continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.add continuousAt_const) ht0
  have cY : ContinuousAt (fun s => (fibre b s).Y) t := by
    exact (cw.continuousAt.sub continuousAt_const).div
      (cw.continuousAt.add continuousAt_const) hw0
  have cA : ContinuousAt (fun s => (fibre b s).A) t := by
    exact (continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.add continuousAt_const) ht0
  have cB : ContinuousAt (fun s => (fibre b s).B) t := by
    exact (cw.continuousAt.sub continuousAt_const).div
      (cw.continuousAt.add continuousAt_const) hw0
  have cC : ContinuousAt (fun s => (fibre b s).C) t := by
    exact ((continuousAt_id.mul cw.continuousAt).sub continuousAt_const).div
      ((continuousAt_id.add continuousAt_const).mul
        (cw.continuousAt.add continuousAt_const)) (mul_ne_zero ht0 hw0)
  rcases hq with ⟨hX, hX', hY, hY', hA, hB, hC, hAB, hAC, hBC⟩
  have eX := continuousAt_const.eventually_lt cX hX
  have eX' := cX.eventually_lt continuousAt_const hX'
  have eY := continuousAt_const.eventually_lt cY hY
  have eY' := cY.eventually_lt continuousAt_const hY'
  have eA := continuousAt_const.eventually_lt cA hA
  have eB := continuousAt_const.eventually_lt cB hB
  have eC := continuousAt_const.eventually_lt cC hC
  have eAB := (cA.mul cB).eventually_lt cC hAB
  have eAC := (cA.mul cC).eventually_lt (cX.mul cB) hAC
  have eBC := (cB.mul cC).eventually_lt (cY.mul cA) hBC
  have eq : ∀ᶠ s in 𝓝 t, Admissible (fibre b s) :=
    eX.and (eX'.and (eY.and (eY'.and (eA.and (eB.and (eC.and
      (eAB.and (eAC.and eBC))))))))
  exact (continuousAt_const.eventually_lt continuousAt_id ht).and
    ((continuousAt_const.eventually_lt cw.continuousAt hw).and eq)

theorem original_in_domain {q : Coords} (hq : Admissible q) :
    FibreDomain (data q) (U q) := by
  refine ⟨U_gt_one hq, ?_, ?_⟩
  · rw [lineV_data hq]
    exact V_gt_one hq
  · rw [fibre_inverse hq]
    exact hq

/-- Every admissible point on the rational curve is an actual CFN realization
with exactly the same labelled conditional distribution. -/
theorem fibre_realizations {p : Params} (hp : Interior p) (hs : Symmetric p)
    (t : ℝ) (ht : FibreDomain (data (coords p)) t) :
    Interior (realize (fibre (data (coords p)) t)) ∧
    Symmetric (realize (fibre (data (coords p)) t)) ∧
    filtered (realize (fibre (data (coords p)) t)) = filtered p ∧
    U (coords (realize (fibre (data (coords p)) t))) = t := by
  have hpi := realize_interior ht.2.2
  have hps := realize_symmetric (fibre (data (coords p)) t)
  have ht0 : t + 1 ≠ 0 := ne_of_gt (by linarith [ht.1])
  have hw0 : lineV (data (coords p)) t + 1 ≠ 0 := ne_of_gt (by linarith [ht.2.1])
  have he : data (coords (realize (fibre (data (coords p)) t))) = data (coords p) := by
    rw [coords_realize ht.2.2]
    exact data_fibre _ t (ne_of_gt (data_S_pos (coords_admissible hp))) ht0 hw0
  refine ⟨hpi, hps, filtered_eq_of_data_eq hpi hp hps hs he, ?_⟩
  rw [coords_realize ht.2.2, U_fibre _ t ht0]

/-- Completeness is in the full seven-edge model: matching data forces both
cherry equalities, then places the candidate on the displayed rational curve. -/
theorem complete_ambient_fibre {p q : Params} (hp : Interior p) (hq : Interior q)
    (hs : Symmetric p) (heq : filtered p = filtered q) :
    Symmetric q ∧ q = realize (fibre (data (coords p)) (U (coords q))) ∧
      FibreDomain (data (coords p)) (U (coords q)) := by
  have hqs := symmetry_forced hp hq hs heq
  have hdata := data_eq_of_filtered_eq hp hq hs hqs heq
  refine ⟨hqs, ?_, ?_⟩
  · rw [hdata, fibre_inverse (coords_admissible hq), realize_coords hq hqs]
  · rw [hdata]
    exact original_in_domain (coords_admissible hq)

/-- A nontrivial open interval of pairwise distinct parameter values has exactly
the same observations. The recovery equation `U(coords(...)) = t` certifies
injectivity of the displayed interval parametrization. -/
theorem interval_of_indistinguishable_parameters {p : Params}
    (hp : Interior p) (hs : Symmetric p) :
    ∃ l u : ℝ, l < U (coords p) ∧ U (coords p) < u ∧
      ∀ t : ℝ, l < t → t < u →
        Interior (realize (fibre (data (coords p)) t)) ∧
        Symmetric (realize (fibre (data (coords p)) t)) ∧
        filtered (realize (fibre (data (coords p)) t)) = filtered p ∧
        U (coords (realize (fibre (data (coords p)) t))) = t := by
  have h := eventually_fibre_domain _ _ (original_in_domain (coords_admissible hp))
  obtain ⟨l, u, hpoint, hsub⟩ := h.exists_Ioo_subset
  refine ⟨l, u, hpoint.1, hpoint.2, ?_⟩
  intro t hlt htu
  exact fibre_realizations hp hs t (hsub ⟨hlt, htu⟩)

/-- Strict interior nonidentifiability throughout the simultaneous equality locus. -/
theorem interior_nonidentifiable {p : Params} (hp : Interior p) (hs : Symmetric p) :
    ∃ q : Params, Interior q ∧ Symmetric q ∧ q ≠ p ∧ filtered q = filtered p := by
  obtain ⟨l, u, hl, hu, hfamily⟩ := interval_of_indistinguishable_parameters hp hs
  let t := (U (coords p) + u) / 2
  have hlt : l < t := by dsimp [t]; linarith
  have htu : t < u := by dsimp [t]; linarith
  have hpt : U (coords p) < t := by dsimp [t]; linarith
  obtain ⟨hpi, hps, heq, hU⟩ := hfamily t hlt htu
  refine ⟨realize (fibre (data (coords p)) t), hpi, hps, ?_, heq⟩
  intro hh
  rw [hh] at hU
  linarith

end FilteredFibres
