module
public import ClockRegions.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions

open Finset

private theorem small_rate {P : Type*} [Fintype P] (a : P → ℝ) (I : P → DistanceInterval)
    (hI : ∀ p : P, (I p).Valid) (zero : ∀ q, (I q).upper = some 0 → a q = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ q u, 0 < a q → (I q).upper = some u → r ≤ u / a q := by
  classical
  let S := univ.filter fun q => 0 < a q ∧ ∃ u, (I q).upper = some u
  let limit := fun q => (I q).upper.getD 0 / a q
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, low⟩ := exists_min_image S limit hS
    obtain ⟨ap, u, hu⟩ := (mem_filter.mp hp).2
    have pos : 0 < u := by
      refine lt_of_le_of_ne ((hI p).1.trans ((hI p).2 u hu)) ?_
      intro he
      exact ap.ne' (zero p (he.symm ▸ hu))
    have hlim : 0 < limit p := by simpa [limit, hu] using div_pos pos ap
    refine ⟨limit p / 2, half_pos hlim, ?_⟩
    intro q v aq hv
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ q, aq, v, hv⟩
    exact (half_le_self hlim.le).trans (by simpa [limit, hv] using low q hq)
  · refine ⟨1, one_pos, ?_⟩
    intro q v aq hv
    exact (hS ⟨q, mem_filter.mpr ⟨mem_univ q, aq, v, hv⟩⟩).elim

theorem eliminate_rate {P : Type*} [Fintype P] (a : P → ℝ) (I : P → DistanceInterval)
    (ha : ∀ p : P, 0 ≤ a p) (hI : ∀ p : P, (I p).Valid) :
    positiveRateExists a I ↔ linearBounds a I := by
  classical
  constructor
  · rintro ⟨r, hr, hbound⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hprod : 0 < r * a p := lt_of_lt_of_le hp (hbound p).1
      by_contra! hnot
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le hnot)) hprod
    · intro q hq
      have huz : r * a q ≤ 0 := (hbound q).2 0 hq
      by_contra hne
      have hqa : 0 < a q := lt_of_le_of_ne (ha q) (Ne.symm hne)
      exact (not_lt_of_ge huz) (mul_pos hr hqa)
    · intro p q u hq
      have hlo := mul_le_mul_of_nonneg_right (hbound p).1 (ha q)
      have hhi := mul_le_mul_of_nonneg_right ((hbound q).2 u hq) (ha p)
      exact hlo.trans ((mul_right_comm r (a p) (a q)).le.trans hhi)
  · rintro ⟨positive, zero, cross⟩
    let S := univ.filter fun p => 0 < (I p).lower
    let lower := fun p => (I p).lower / a p
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, high⟩ := exists_max_image S lower hS
      have lp := (mem_filter.mp hp).2
      have ap := positive p lp
      have pos : 0 < lower p := div_pos lp ap
      refine ⟨lower p, pos, fun q => ⟨?_, ?_⟩⟩
      · by_cases lq : 0 < (I q).lower
        · exact (div_le_iff₀ (positive q lq)).mp (high q (mem_filter.mpr ⟨mem_univ q, lq⟩))
        · exact (le_of_not_gt lq).trans (mul_nonneg pos.le (ha q))
      · intro u hu
        unfold lower
        rw [div_mul_eq_mul_div, div_le_iff₀ ap]
        exact cross p q u hu
    · obtain ⟨r, hr, small⟩ := small_rate a I hI zero
      refine ⟨r, hr, fun q => ⟨?_, ?_⟩⟩
      · have lq : (I q).lower ≤ 0 :=
          le_of_not_gt fun h => hS ⟨q, mem_filter.mpr ⟨mem_univ q, h⟩⟩
        exact lq.trans (mul_nonneg hr.le (ha q))
      · intro u hu
        rcases (ha q).eq_or_lt with hq | hq
        · rw [← hq, mul_zero]
          exact (hI q).1.trans ((hI q).2 u hu)
        · exact (le_div_iff₀ hq).mp (small q u hq hu)

end ClockRegions
