module

public import FragmentMixture.Defs

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal
open Classical

noncomputable section

namespace FragmentMixture

/-- A finite mixture of proper geometric length laws has unit mass. -/
theorem fragment_length_normalized {C : Type*} [Fintype C]
    (m : GeometricMixture C) (hweight : ∑ c, m.weight c = 1)
    (hcontinuation : ∀ c, 0 ≤ m.continuation c ∧ m.continuation c < 1) :
    (∑' n : ℕ, fragmentLength m (n + 1)) = 1 := by
  have hseries (c : C) : Summable (geomPart m c) := by
    exact (summable_geometric_of_lt_one (hcontinuation c).1 (hcontinuation c).2).mul_left _
  have hmass (c : C) : (∑' n, geomPart m c n) = m.weight c := by
    unfold geomPart
    rw [tsum_mul_left, tsum_geometric_of_lt_one (hcontinuation c).1 (hcontinuation c).2]
    field_simp [(sub_pos.mpr (hcontinuation c).2).ne']
  have heq (n : ℕ) : fragmentLength m (n + 1) = ∑ c, geomPart m c n := by
    simp [fragmentLength]
  simp_rw [heq]
  rw [Summable.tsum_finsetSum (fun c _ => hseries c)]
  simp_rw [hmass]
  exact hweight

theorem stationary_class_renewal {C : Type*} [Fintype C]
    (m : GeometricMixture C) (q : ℕ → ℝ) (n : ℕ) :
    renewalStep m q n = ∑ c, classPart m q c n := by
  unfold renewalStep classPart
  have h (k : ℕ) : fragmentLength m (k + 1) = ∑ c, geomPart m c k := by
    simp [fragmentLength]
  simp_rw [h, Finset.sum_mul]
  exact Finset.sum_comm

theorem geometric_class_recurrence {C : Type*}
    (m : GeometricMixture C) (q : ℕ → ℝ) (c : C) (n : ℕ) :
    classPart m q c (n + 1) = geomPart m c 0 * q n +
      m.continuation c * classPart m q c n := by
  unfold classPart
  rw [Finset.sum_range_succ']
  rw [Finset.mul_sum, add_comm (geomPart m c 0 * q n)]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hidx : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
    rw [hidx]
    unfold geomPart
    rw [pow_succ]
    ring

theorem arrival_factorization {C : Type*} [Fintype C]
    (m : GeometricMixture C) (F : Kind → C → ℝ) (start : ℝ)
    (tau : Option Kind → Kind → ℝ) (v : Kind) (c : C) :
    denseArrival m F start tau v c = oneArrival m F start tau v c := by
  have hsum :
      (∑ u, ∑ d, F u d * (1 - m.continuation d) * tau (some u) v * m.weight c) =
      m.weight c * (∑ u, tau (some u) v * ∑ d, (1 - m.continuation d) * F u d) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro d _
    ring
  unfold denseArrival oneArrival openMass
  rw [hsum]
  ring


theorem projected_mass_reverses {Ω H : Type*} [Fintype Ω] [DecidableEq H]
    (mass : Ω → ℝ) (project : Ω → H) (reverse : Ω ≃ Ω) (transpose : H ≃ H)
    (hweight : ∀ x, mass (reverse x) = mass x)
    (hproject : ∀ x, project (reverse x) = transpose (project x)) (h : H) :
    projectedMass mass project (transpose h) = projectedMass mass project h := by
  unfold projectedMass
  apply Fintype.sum_equiv reverse.symm _ _
  intro x
  obtain ⟨y, rfl⟩ := reverse.surjective x
  simp [hweight, hproject, transpose.injective.eq_iff]

theorem history_degree_expression {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (edges : Finset (V × V)) (q : V → ℝ) (J : V → V → ℝ)
    (hq : ∀ v, q v ≠ 0) (degree : V → ℕ)
    (hc : ∀ v, degree v = childCount edges v + if v = r then 0 else 1) :
    rootedHistoryWeight r edges q J =
      (∏ e ∈ edges, J e.1 e.2) / ∏ v, q v ^ ((degree v : ℤ) - 1) := by
  have hden : (∏ e ∈ edges, q e.1) = ∏ v, q v ^ childCount edges v := by
    rw [← Finset.prod_fiberwise' edges Prod.fst q]
    unfold childCount
    simp only [Finset.prod_const]
  have hpart : ∏ v, q v ^ ((degree v : ℤ) - 1) =
      (∏ v, q v ^ childCount edges v) / q r := by
    calc
      _ = ∏ v, q v ^ childCount edges v / (if v = r then q r else 1) := by
        apply Finset.prod_congr rfl
        intro v _
        by_cases hv : v = r
        · subst v
          simp only [hc r, ite_true, Nat.add_zero, zpow_sub₀ (hq r), zpow_natCast, zpow_one]
        · simp only [hc v, hv, ite_false, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
            zpow_natCast, div_one]
      _ = _ := by
        rw [Finset.prod_div_distrib]
        simp
  unfold rootedHistoryWeight
  rw [Finset.prod_div_distrib, hden, hpart]
  simp only [div_div_eq_mul_div]
  ring

theorem character_edge_reverses {S : Type*} [Fintype S]
    (pi : S → ℝ) (P : S → S → ℝ) (A B : S → ℝ)
    (hbal : ∀ x y, pi x * P x y = pi y * P y x) :
    (∑ x, pi x * A x * (∑ y, P x y * B y)) =
      ∑ y, pi y * B y * (∑ x, P y x * A x) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (pi x * P x y) * (A x * B y) := by ring
    _ = (pi y * P y x) * (A x * B y) := by rw [hbal]
    _ = _ := by ring

/-- The mass excluded by a shared cap is bounded by the sum of
the individual tail bounds before imposing any evidence. -/
theorem finite_cap_union {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    (law : Measure Ω) (tails : V → Set Ω) (omitted : Set Ω)
    (hsub : omitted ⊆ ⋃ v, tails v) (δ : ℝ≥0∞) (hδ : ∀ v, law (tails v) ≤ δ) :
    law omitted ≤ Fintype.card V • δ := by
  calc
    law omitted ≤ law (⋃ v, tails v) := measure_mono hsub
    _ ≤ ∑ v, law (tails v) := measure_iUnion_fintype_le law tails
    _ ≤ ∑ _v : V, δ := Finset.sum_le_sum (fun v _ => hδ v)
    _ = _ := by simp

theorem cap_probability_bound (retained omitted : ℝ) (hidden : ℕ)
    (q : ℕ → ℝ) (B : ℕ) (hh : 0 ≤ omitted)
    (hcap : omitted ≤ cutoffRadius hidden q B) (hnorm : retained + omitted ≤ 1) :
    retained ≤ retained + omitted ∧
      retained + omitted ≤ min 1 (retained + cutoffRadius hidden q B) := by
  exact ⟨le_add_of_nonneg_right hh, le_min hnorm (by linarith)⟩

theorem cap_posterior_bound (retained omitted delta : ℝ)
    (hr : 0 < retained) (ho : 0 ≤ omitted ∧ omitted ≤ delta) :
    omitted / (retained + omitted) ≤ delta / (retained + delta) := by
  apply (div_le_div_iff₀ (by linarith [ho.1]) (by linarith [ho.1, ho.2])).mpr
  have hb := mul_le_mul_of_nonneg_right ho.2 hr.le
  nlinarith

end FragmentMixture
