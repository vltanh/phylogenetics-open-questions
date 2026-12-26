module

public import ShimodairaWeights.GridAnalytic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace ShimodairaWeights

private theorem round_up {p x : ℝ} (hp : p < 1) (hx : x ∈ Icc p 1) (bins : ℕ)
    (hb : 0 < bins) :
    ∃ k : ℕ, k ≤ bins ∧
      x ≤ p + (1 - p) * (k : ℝ) / (bins : ℝ) ∧
      p + (1 - p) * (k : ℝ) / (bins : ℝ) ≤ 1 ∧
      p + (1 - p) * (k : ℝ) / (bins : ℝ) - x ≤ (1 - p) / (bins : ℝ) := by
  let step := (1 - p) / (bins : ℝ)
  have hs : 0 < step := div_pos (sub_pos.mpr hp) (by exact_mod_cast hb)
  let k := ⌈(x - p) / step⌉₊
  have hFull : step * (bins : ℝ) = 1 - p := by
    change (1 - p) / (bins : ℝ) * (bins : ℝ) = 1 - p
    have hn : (bins : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
  have hk : k ≤ bins := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hs, mul_comm, hFull]
    linarith [hx.2]
  have hLo : x - p ≤ (k : ℝ) * step :=
    (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hHi : (k : ℝ) * step < (x - p) + step := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hx.1) hs.le)) hs
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hs.ne'] at h
  have hEnd : (k : ℝ) * step ≤ 1 - p := by
    rw [← hFull, mul_comm step]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs.le
  have hGrid : (1 - p) * (k : ℝ) / (bins : ℝ) = (k : ℝ) * step := by
    unfold step
    ring
  refine ⟨k, hk, ?_, ?_, ?_⟩ <;> rw [hGrid] <;> linarith

private noncomputable def gridPoints (d : ℕ) (p : ℝ) (bins : ℕ) : Finset (Scores d) := by
  classical
  exact Finset.univ.image (fun k : Fin d → Fin (bins + 1) =>
    fun i => p + (1 - p) * ((k i).val : ℝ) / (bins : ℝ))

private theorem mem_gridPoints {d : ℕ} (p : ℝ) (bins : ℕ) (u : Scores d) :
    u ∈ gridPoints d p bins ↔ OnGrid p bins u := by
  classical
  unfold gridPoints OnGrid
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩ i
    exact ⟨(k i).val, Nat.le_of_lt_succ (k i).isLt, rfl⟩
  · intro hu
    choose k hBound he using hu
    exact ⟨fun i => ⟨k i, Nat.lt_succ_of_le (hBound i)⟩, funext fun i => (he i).symm⟩

private theorem feasible_grid_min {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (p : ℝ) (hp : p ≤ 1)
    (design : Finset (Scores d)) (bins : ℕ) (hb : 0 < bins) :
    ∃ v, OnGrid p bins v ∧ MarginalFeasible law p v ∧
      ∀ u, OnGrid p bins u → MarginalFeasible law p u →
        designRisk law design v ≤ designRisk law design u := by
  classical
  let S := (gridPoints d p bins).filter (MarginalFeasible law p)
  have hOne : OnGrid p bins (fun _ : Fin d => 1) := by
    intro i
    refine ⟨bins, le_rfl, ?_⟩
    have hn : (bins : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring
  have hFull : MarginalFeasible law p (fun _ => 1) := by
    refine ⟨fun _ => ⟨hp, le_rfl⟩, ?_⟩
    have hSet : {z : Scores d | ∀ i, normalCDF (z i + 0) ≤ 1} = univ := by
      ext z
      simp [fun i : Fin d => (normalCDF_lt_one (z i)).le]
    unfold marginalRetention
    rw [hSet, measureReal_def, measure_univ, ENNReal.toReal_one]
    exact hp
  have hNonempty : S.Nonempty := ⟨fun _ => 1,
    Finset.mem_filter.mpr ⟨(mem_gridPoints _ _ _).mpr hOne, hFull⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (designRisk law design) hNonempty
  have hv' := Finset.mem_filter.mp hv
  exact ⟨v, (mem_gridPoints _ _ _).mp hv'.1, hv'.2, fun u hu hFe =>
    hmin u (Finset.mem_filter.mpr ⟨(mem_gridPoints _ _ _).mpr hu, hFe⟩)⟩

theorem grid_coverage_and_risk {d : ℕ} (law : Measure (Scores d))
    [IsProbabilityMeasure law] (margins : NormalMargins law) (p : ℝ)
    (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (design : Finset (Scores d)) (hne : design.Nonempty)
    (bins : ℕ) (hb : 0 < bins) :
    ∃ v, OnGrid p bins v ∧ MarginalFeasible law p v ∧
      (∀ u, OnGrid p bins u → MarginalFeasible law p u →
        designRisk law design v ≤ designRisk law design u) ∧
      ∀ u, MarginalFeasible law p u →
        designRisk law design v ≤ designRisk law design u +
          Real.sqrt ((1 - p) / (bins : ℝ)) * gridConstant design := by
  obtain ⟨v, hvG, hvF, hMin⟩ := feasible_grid_min law p hp.2.le design bins hb
  refine ⟨v, hvG, hvF, hMin, ?_⟩
  intro u hu
  choose k hK hLo hHi hMesh using (fun i => round_up hp.2 (hu.1 i) bins hb)
  let w : Scores d := fun i => p + (1 - p) * (k i : ℝ) / (bins : ℝ)
  have hwG : OnGrid p bins w := fun i => ⟨k i, hK i, rfl⟩
  have hwF : MarginalFeasible law p w :=
    ⟨fun i => ⟨(hu.1 i).1.trans (hLo i), hHi i⟩,
      hu.2.trans (marginalRetention_mono (fun _ => 0) hLo)⟩
  apply (hMin w hwG hwF).trans
  have hPos (i : Fin d) : 0 < u i :=
    (by linarith [hp.1] : 0 < p).trans_le (hu.1 i).1
  exact risk_increment_le law margins design hne u w _ hPos hLo hHi hMesh

end ShimodairaWeights
