import Rarefaction.Bias

namespace Rarefaction
open Finset

/-- At exponent one, the endpoint convention agrees with the elementary minimum formula. -/
theorem balanceWeight_one (m k : ℕ) (hk : k ≤ m) :
    balanceWeight 1 m k = 2 * min (k : ℝ) ((m : ℝ)-k) / m := by
  unfold balanceWeight
  split_ifs with h
  · rcases h with h | h
    · simp [h]
    · have hkm : k = m := le_antisymm hk h
      simp [hkm]
  · simp

/-- The balance score lies below its increasing linear branch. -/
theorem balanceWeight_one_le_linear (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    balanceWeight 1 m k ≤ 2 * (k : ℝ) / m := by
  rw [balanceWeight_one m k hk]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (min_le_left (k : ℝ) ((m : ℝ)-k)) (by norm_num)

/-- Equality on the increasing branch holds exactly on the first half of the sample. -/
theorem balanceWeight_one_eq_linear_iff (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    balanceWeight 1 m k = 2 * (k : ℝ) / m ↔ 2*k ≤ m := by
  rw [balanceWeight_one m k hk]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro h
    have he : min (k : ℝ) ((m : ℝ)-k) = (k : ℝ) := by
      have h' := (div_left_inj' hm0).mp h
      linarith
    have hle : (k : ℝ) ≤ (m : ℝ)-k := min_eq_left_iff.mp he
    have htwice : 2*(k : ℝ) ≤ m := by linarith
    exact_mod_cast htwice
  · intro h
    have htwice : 2*(k : ℝ) ≤ m := by exact_mod_cast h
    have hk' : (k : ℝ) ≤ (m : ℝ)-k := by linarith
    rw [min_eq_left hk']

/-- The expected increasing branch is unchanged by sampling without replacement. -/
theorem sampleMean_linear_cut {α : Type*} [DecidableEq α] (U A : Finset α)
    (hAU : A ⊆ U) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (fun S => 2 * ((S ∩ A).card : ℝ) / m) =
      2 * (A.card : ℝ) / U.card := by
  have hsum (S : Finset α) :
      (∑ i ∈ S, if i ∈ A then (2 : ℝ) else 0) = 2 * ((S ∩ A).card : ℝ) := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp [nsmul_eq_mul, mul_comm]
  have h := sampleMean_average U m hm hmN (fun i => if i ∈ A then (2 : ℝ) else 0)
  simp_rw [hsum] at h
  simpa [inter_eq_right.mpr hAU] using h

/-- Above twice the observed count on the smaller side, exponent-one rarefaction is unbiased. -/
theorem balance_one_unbiased_of_threshold {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (m : ℕ) (hm : 0 < m)
    (hmN : m ≤ U.card) (hthreshold : 2*A.card ≤ m) :
    sampleMean U m (fun S => balanceWeight 1 m (S ∩ A).card) =
      2 * (A.card : ℝ) / U.card := by
  rw [← sampleMean_linear_cut U A hAU m hm hmN]
  unfold sampleMean
  congr 1
  apply sum_congr rfl
  intro S hS
  have hSm := (mem_powersetCard.mp hS).2
  have hk : (S ∩ A).card ≤ m := by
    simpa [hSm] using card_le_card (inter_subset_left : S ∩ A ⊆ S)
  apply (balanceWeight_one_eq_linear_iff m _ hm hk).2
  have ha := card_le_card (inter_subset_right : S ∩ A ⊆ A)
  omega

/-- Below twice a side's population count, some feasible sample has a majority on that side. -/
theorem exists_sample_above_half {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (m : ℕ) (hm : 0 < m)
    (hmN : m ≤ U.card) (hbelow : m < 2*A.card) :
    ∃ S ∈ U.powersetCard m, m < 2*(S ∩ A).card := by
  by_cases hma : m ≤ A.card
  · obtain ⟨S, hSA, hSm⟩ := exists_subset_card_eq hma
    refine ⟨S, mem_powersetCard.mpr ⟨hSA.trans hAU, hSm⟩, ?_⟩
    rw [inter_eq_left.mpr hSA, hSm]
    omega
  · obtain ⟨S, hAS, hSU, hSm⟩ :=
      exists_subsuperset_card_eq hAU (by omega : A.card ≤ m) hmN
    refine ⟨S, mem_powersetCard.mpr ⟨hSU, hSm⟩, ?_⟩
    simpa [inter_eq_right.mpr hAS] using hbelow

/-- Below the threshold the bias relative to the increasing linear branch is strictly negative. -/
theorem balance_one_strict_of_below_threshold {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (m : ℕ) (hm : 0 < m)
    (hmN : m ≤ U.card) (hbelow : m < 2*A.card) :
    sampleMean U m (fun S => balanceWeight 1 m (S ∩ A).card) <
      2 * (A.card : ℝ) / U.card := by
  rw [← sampleMean_linear_cut U A hAU m hm hmN]
  have hC : (0 : ℝ) < U.card.choose m := by exact_mod_cast Nat.choose_pos hmN
  have hcard (S : Finset α) (hS : S ∈ U.powersetCard m) : (S ∩ A).card ≤ m := by
    have hSm := (mem_powersetCard.mp hS).2
    simpa [hSm] using card_le_card (inter_subset_left : S ∩ A ⊆ S)
  unfold sampleMean
  apply div_lt_div_of_pos_right _ hC
  apply sum_lt_sum
  · intro S hS
    exact balanceWeight_one_le_linear m _ hm (hcard S hS)
  · obtain ⟨S, hS, hmajority⟩ := exists_sample_above_half U A hAU m hm hmN hbelow
    refine ⟨S, hS, ?_⟩
    apply lt_of_le_of_ne (balanceWeight_one_le_linear m _ hm (hcard S hS))
    intro heq
    have hle := (balanceWeight_one_eq_linear_iff m _ hm (hcard S hS)).mp heq
    omega

/-- Exact finite-sample characterization of unbiased exponent-one balance on the smaller side. -/
theorem balance_one_unbiased_iff {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (hsmall : 2*A.card ≤ U.card)
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (fun S => balanceWeight 1 m (S ∩ A).card) =
      balanceWeight 1 U.card A.card ↔ 2*A.card ≤ m := by
  have hN : 0 < U.card := lt_of_lt_of_le hm hmN
  have hbase := (balanceWeight_one_eq_linear_iff U.card A.card hN
    (card_le_card hAU)).mpr hsmall
  rw [hbase]
  constructor
  · intro h
    by_contra hnot
    have hlt := balance_one_strict_of_below_threshold U A hAU m hm hmN (by omega)
    linarith
  · exact balance_one_unbiased_of_threshold U A hAU m hm hmN

/-- Finite linearity for actual subset averages, before any distributional reduction. -/
theorem sampleMean_diversity_as_sum {α ε : Type*} [DecidableEq α]
    (U : Finset α) (m : ℕ) (edges : Finset ε) (A : ε → Finset α)
    (length : ε → ℝ) (f : ε → ℕ → ℝ) :
    sampleMean U m (diversity edges A length f) =
      ∑ e ∈ edges, length e * sampleMean U m (fun S => f e (S ∩ A e).card) := by
  unfold sampleMean diversity
  rw [sum_comm]
  simp [sum_div, mul_sum, mul_div_assoc]

/-- Whole-tree sharp criterion. Zero-length edges impose no restriction. Each cut is
oriented toward a smaller population side; this is always possible for an unrooted tree. -/
theorem expected_bwpd_one_unbiased_iff {α ε : Type*} [DecidableEq α]
    (U : Finset α) (edges : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hAU : ∀ e ∈ edges, A e ⊆ U) (hsmall : ∀ e ∈ edges, 2*(A e).card ≤ U.card)
    (hl : ∀ e ∈ edges, 0 ≤ length e) (m : ℕ) (hm : 0 < m) (hmN : m ≤ U.card) :
    sampleMean U m (bwpd edges A length 1 m) = bwpd edges A length 1 U.card U ↔
      ∀ e ∈ edges, length e = 0 ∨ 2*(A e).card ≤ m := by
  have hN : 0 < U.card := lt_of_lt_of_le hm hmN
  have hfull : bwpd edges A length 1 U.card U =
      ∑ e ∈ edges, length e * balanceWeight 1 U.card (A e).card := by
    unfold bwpd diversity
    apply sum_congr rfl
    intro e he
    rw [inter_eq_right.mpr (hAU e he)]
  have hmean : sampleMean U m (bwpd edges A length 1 m) =
      ∑ e ∈ edges, length e * sampleMean U m (fun S => balanceWeight 1 m (S ∩ A e).card) := by
    exact sampleMean_diversity_as_sum U m edges A length _
  have hbase (e : ε) (he : e ∈ edges) :
      balanceWeight 1 U.card (A e).card = 2 * ((A e).card : ℝ) / U.card :=
    (balanceWeight_one_eq_linear_iff U.card (A e).card hN
      (card_le_card (hAU e he))).mpr (hsmall e he)
  have hle (e : ε) (he : e ∈ edges) :
      sampleMean U m (fun S => balanceWeight 1 m (S ∩ A e).card) ≤
        balanceWeight 1 U.card (A e).card := by
    rw [hbase e he]
    by_cases ht : 2*(A e).card ≤ m
    · exact (balance_one_unbiased_of_threshold U (A e) (hAU e he) m hm hmN ht).le
    · exact (balance_one_strict_of_below_threshold U (A e) (hAU e he) m hm hmN
        (by omega)).le
  rw [hmean, hfull]
  constructor
  · intro heq e he
    by_cases hz : length e = 0
    · exact Or.inl hz
    · right
      by_contra hnot
      have hlen : 0 < length e := lt_of_le_of_ne (hl e he) (Ne.symm hz)
      have hstrict :
          sampleMean U m (fun S => balanceWeight 1 m (S ∩ A e).card) <
            balanceWeight 1 U.card (A e).card := by
        rw [hbase e he]
        exact balance_one_strict_of_below_threshold U (A e) (hAU e he) m hm hmN (by omega)
      have hsum := sum_lt_sum
        (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) (hl j hj))
        ⟨e, he, mul_lt_mul_of_pos_left hstrict hlen⟩
      linarith
  · intro h
    apply sum_congr rfl
    intro e he
    rcases h e he with hz | ht
    · simp [hz]
    · rw [(balance_one_unbiased_iff U (A e) (hAU e he) (hsmall e he) m hm hmN).mpr ht]

end Rarefaction
