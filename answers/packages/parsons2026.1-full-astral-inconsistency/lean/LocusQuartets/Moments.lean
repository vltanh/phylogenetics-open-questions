module

public import LocusQuartets.Family

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology MeasureTheory ProbabilityTheory

theorem Menu.second_bound {k : ℕ} (d : Menu k) :
    |d.run (fun x => ‖x^2‖)| ≤ ((k:ℝ)+1)^8 := by
  calc
    _ ≤ ∑ r, |d.mass r * ‖r.diff^2‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, d.mass r * ((k:ℝ)+1)^8 := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul,abs_of_nonneg (d.nonneg _),Real.norm_eq_abs,abs_abs,abs_pow,
        show 8 = 4 * 2 by decide, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) r.bound 2)
        (d.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, d.total,one_mul]

theorem Family.second (b : Family) {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/32) :
    MemLp id 2 (b.distribution hz) := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  apply integrable_sum_measure (fun k => (b.part_spec hz k (fun x => x^2)).1)
  have h := summable_pow_mul_geometric_of_norm_lt_one 8
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have hh := ((summable_nat_add_iff 1).mpr h).mul_left 2
  apply hh.of_norm_bounded
  intro k
  rw [(b.part_spec hz k (fun x => ‖x^2‖)).2,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (proposals_nonneg hz k)]
  refine (mul_le_mul (proposals_le_pow hz k) (b k).second_bound
    (abs_nonneg _) (by positivity)).trans ?_
  rw [Nat.cast_add,Nat.cast_one,pow_succ (1/2 : ℝ) k]
  calc
    _ ≤ (1/2:ℝ)^k * ((k:ℝ)+1)^8 := by gcongr; linarith
    _ = _ := by ring

theorem Family.sample_second (b : Family) {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/32)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h : Replicates μ X (b.events z)) (i : ℕ) :
    MemLp (X i) 2 μ :=
  (b.second hz hs).comp_measurePreserving (f := X i) ⟨h.1 i,b.sample_map hz h i⟩

end LocusQuartets
