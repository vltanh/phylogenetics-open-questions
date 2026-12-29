import CladeLengths.Boundary

namespace CladeLengths
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem root_weight_kingman (s : ℕ) (hbase : 2 ≤ Fintype.card ι + s) (b : ι → Bool) :
    rootWeight s b = kingmanWeight (Fintype.card ι + s + splitCount b) := by
  rw [root_weight_formula s hbase b]
  unfold kingmanWeight
  have h : 1 ≤ Fintype.card ι + s + splitCount b := by omega
  rw [Nat.cast_sub h]
  push_cast
  rw [div_div]

theorem subset_deletion_expectation (s : ℕ) (I : Finset ι) (x : ι → ℝ) :
    subsetDeletion s I x = ∑ b, subsetVertex s I b * bernoulli x b := by
  unfold subsetDeletion rawDeletion subsetVertex
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  calc
    (∑ i ∈ I, if b i then rootWeight s b * bernoulli x b else 0) =
        (∑ i ∈ I, if b i then (1 : ℝ) else 0) * (rootWeight s b * bernoulli x b) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      cases b i <;> simp
    _ = _ := by simp; ring

theorem split_count_le (b : ι → Bool) : splitCount b ≤ Fintype.card ι := by
  unfold splitCount
  exact (card_filter_le _ _).trans_eq (card_univ)

theorem filter_count_update_true (I : Finset ι) (j : ι) (hj : j ∈ I)
    (b : ι → Bool) (hb : b j = false) :
    (I.filter fun i => Function.update b j true i = true).card =
      (I.filter fun i => b i = true).card + 1 := by
  have seteq : (I.filter fun i => Function.update b j true i = true) =
      insert j (I.filter fun i => b i = true) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [hj]
    · simp [hij, Function.update_of_ne hij]
  rw [seteq, card_insert_of_notMem (by simp [hb])]

theorem filter_count_update_outside (I : Finset ι) (j : ι) (hj : j ∉ I) (b : ι → Bool) :
    (I.filter fun i => Function.update b j true i = true).card =
      (I.filter fun i => b i = true).card := by
  congr 1
  ext i
  by_cases hi : i ∈ I
  · have hij : i ≠ j := by rintro rfl; exact hj hi
    simp [hi, Function.update_of_ne hij]
  · simp [hi]

theorem split_count_update_true (j : ι) (b : ι → Bool) (hb : b j = false) :
    splitCount (Function.update b j true) = splitCount b + 1 :=
  filter_count_update_true univ j (mem_univ _) b hb

theorem kingman_inside_slope (K a : ℝ) (hK : 2 ≤ K) :
    (a + 1) * kingmanWeight (K + 1) - a * kingmanWeight K =
      2 * (K - 1 - 2 * a) / ((K - 1) * K * (K + 1)) := by
  unfold kingmanWeight
  have h1 : K - 1 ≠ 0 := by linarith
  have h2 : K ≠ 0 := by linarith
  have h3 : K + 1 ≠ 0 := by linarith
  rw [show K + 1 - 1 = K by ring]
  field_simp [h1, h2, h3]
  ring

theorem kingman_outside_slope (K a : ℝ) (hK : 2 ≤ K) :
    a * kingmanWeight (K + 1) - a * kingmanWeight K =
      -4 * a / ((K - 1) * K * (K + 1)) := by
  unfold kingmanWeight
  have h1 : K - 1 ≠ 0 := by linarith
  have h2 : K ≠ 0 := by linarith
  have h3 : K + 1 ≠ 0 := by linarith
  rw [show K + 1 - 1 = K by ring]
  field_simp [h1, h2, h3]
  ring

theorem recovery_constant_pos (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    0 < recoveryConstant r s := by
  unfold recoveryConstant
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  apply div_pos
  · positivity
  · apply mul_pos
    · apply mul_pos <;> linarith
    · linarith

theorem scalar_inside_lower_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (K a : ℝ) (hK : 2 ≤ K) (hupper : K ≤ 2 * (r : ℝ) + s - 1)
    (hnum : (s : ℝ) ≤ K - 1 - 2 * a) :
    recoveryConstant r s ≤ (a + 1) * kingmanWeight (K + 1) - a * kingmanWeight K := by
  rw [kingman_inside_slope K a hK]
  unfold recoveryConstant
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hKm : 0 < K - 1 := by linarith
  have hKp : 0 < K := by linarith
  have hKplus : 0 < K + 1 := by linarith
  have hD : 0 < (K - 1) * K * (K + 1) := by positivity
  have hN : 0 < (2 * (r : ℝ) + s) * (2 * (r : ℝ) + s - 1) *
      (2 * (r : ℝ) + s - 2) := by
    apply mul_pos
    · apply mul_pos <;> linarith
    · linarith
  have hden : (K - 1) * K * (K + 1) ≤
      (2 * (r : ℝ) + s) * (2 * (r : ℝ) + s - 1) * (2 * (r : ℝ) + s - 2) := by
    calc
      (K - 1) * K * (K + 1) ≤
          (2 * (r : ℝ) + s - 2) * (2 * (r : ℝ) + s - 1) * (2 * (r : ℝ) + s) := by
        have hprod := mul_le_mul (show K - 1 ≤ 2 * (r : ℝ) + s - 2 by linarith)
          hupper hKp.le (by linarith)
        exact mul_le_mul hprod (by linarith) hKplus.le
          (mul_nonneg (by linarith) (by linarith))
      _ = _ := by ring
  apply (div_le_div_iff₀ hN hD).mpr
  have hleft := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * (s : ℝ) by positivity)
  have hright := mul_le_mul_of_nonneg_right hnum hN.le
  nlinarith

/-- Concrete vertex differences supply every hypothesis used by the
global finite-coordinate comparison; no inverse property is assumed. -/
theorem subset_vertex_inside (s : ℕ) (hs : 1 ≤ s) (I : Finset ι) (j : ι)
    (hj : j ∈ I) (b : ι → Bool) (hb : b j = false) :
    recoveryConstant (Fintype.card ι) s ≤
      subsetVertex s I (Function.update b j true) - subsetVertex s I b := by
  have hr : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hbase : 2 ≤ Fintype.card ι + s := by omega
  have hcount := split_count_update_true j b hb
  have hIc := filter_count_update_true I j hj b hb
  have hk := split_count_le (Function.update b j true)
  rw [hcount] at hk
  have ha : (I.filter fun i => b i = true).card ≤ splitCount b := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hK : (2 : ℝ) ≤ Fintype.card ι + s + splitCount b := by exact_mod_cast (show 2 ≤ Fintype.card ι + s + splitCount b by omega)
  have hupper : (Fintype.card ι : ℝ) + s + splitCount b ≤ 2 * Fintype.card ι + s - 1 := by
    have hk' : (splitCount b : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hk
    linarith
  have hnum : (s : ℝ) ≤ Fintype.card ι + s + splitCount b - 1 -
      2 * (I.filter fun i => b i = true).card := by
    have hk' : (splitCount b : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hk
    have ha' : ((I.filter fun i => b i = true).card : ℝ) ≤ splitCount b := by exact_mod_cast ha
    linarith
  have bound := scalar_inside_lower_bound (Fintype.card ι) s hr hs
    (Fintype.card ι + s + splitCount b) ((I.filter fun i => b i = true).card) hK hupper hnum
  unfold subsetVertex
  rw [root_weight_kingman s hbase, root_weight_kingman s hbase, hcount, hIc]
  push_cast
  simpa only [add_assoc] using bound

theorem subset_vertex_outside (s : ℕ) (hs : 1 ≤ s) (I : Finset ι) (j : ι)
    (hj : j ∉ I) (b : ι → Bool) (hb : b j = false) :
    subsetVertex s I (Function.update b j true) - subsetVertex s I b ≤ 0 := by
  have hr : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hbase : 2 ≤ Fintype.card ι + s := by omega
  have hcount := split_count_update_true j b hb
  have hIc := filter_count_update_outside I j hj b
  unfold subsetVertex
  rw [root_weight_kingman s hbase, root_weight_kingman s hbase, hcount, hIc]
  push_cast
  have hK : (2 : ℝ) ≤ Fintype.card ι + s + splitCount b := by
    exact_mod_cast (show 2 ≤ Fintype.card ι + s + splitCount b by omega)
  have he := kingman_outside_slope (Fintype.card ι + s + splitCount b)
    ((I.filter fun i => b i = true).card) hK
  have hratio : -4 * ((I.filter fun i => b i = true).card : ℝ) /
      (((Fintype.card ι : ℝ) + s + splitCount b - 1) *
      (Fintype.card ι + s + splitCount b) * (Fintype.card ι + s + splitCount b + 1)) ≤ 0 := by
    have hm : (0 : ℝ) < Fintype.card ι + s + splitCount b - 1 := by linarith
    have hp : (0 : ℝ) < Fintype.card ι + s + splitCount b := by linarith
    have hpp : (0 : ℝ) < Fintype.card ι + s + splitCount b + 1 := by linarith
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact (mul_pos (mul_pos hm hp) hpp).le
  have hle : ((I.filter fun i => b i = true).card : ℝ) *
      kingmanWeight ((Fintype.card ι : ℝ) + s + splitCount b + 1) -
      ((I.filter fun i => b i = true).card : ℝ) *
      kingmanWeight (Fintype.card ι + s + splitCount b) ≤ 0 := by
    rw [he]
    exact hratio
  simpa only [add_assoc] using hle

end CladeLengths
