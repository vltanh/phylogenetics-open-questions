module

public import GreedyTrace.Main

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma mismatch_bound {R C : Finset ℕ} (h : C ⊆ R) :
    min (early R).card (late R).card ≤
      min C.card (R.card - C.card) + ((early R \ C) ∪ late C).card := by
  have hc := lost_count h
  have hR := parity_card R
  have hC := parity_card C
  have hsub := card_le_card (early_mono h)
  omega

lemma mismatch_subset {R C : Finset ℕ} (h : C ⊆ R) :
    (early R \ C) ∪ late C ⊆ R :=
  union_subset (sdiff_subset.trans (early_subset R)) ((late_subset C).trans h)

lemma loss_lower {R C : Finset ℕ} {n : ℕ} {b : ℤ} (hC : C ⊆ R) (hb : 0 ≤ b)
    (hs : b ≤ (n : ℤ) * (max C.card (R.card - C.card) : ℕ))
    (hm : ∀ i ∈ R, b ≤ matchWeight n i) :
    b * (min (early R).card (late R).card : ℕ) ≤ loss n ⟨R, 0⟩ ⟨C, true⟩ := by
  let M := (early R \ C) ∪ late C
  let p := min C.card (R.card - C.card)
  let q := max C.card (R.card - C.card)
  have hsum : b * (M.card : ℤ) ≤ ∑ i ∈ M, matchWeight n i := by
    calc
      b * (M.card : ℤ) = ∑ _i ∈ M, b := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun i hi => hm i (mismatch_subset hC hi))
  have hsize : (min (early R).card (late R).card : ℕ) ≤ p + M.card := mismatch_bound hC
  have hpq : q * p = C.card * (R.card - C.card) := by
    unfold q p
    cases le_total C.card (R.card - C.card) with
    | inl hl => rw [max_eq_right hl, min_eq_left hl, mul_comm]
    | inr hl => rw [max_eq_left hl, min_eq_right hl]
  have hcast : (q : ℤ) * p = C.card * ((R.card : ℤ) - C.card) := by
    rw [← Nat.cast_mul, hpq, Nat.cast_mul, Nat.cast_sub (card_le_card hC)]
  have hbound := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsize) hb
  have hprod := mul_le_mul_of_nonneg_right hs (show 0 ≤ (p : ℤ) by positivity)
  change b * (p : ℤ) ≤ (n : ℤ) * q * p at hprod
  rw [mul_assoc, hcast] at hprod
  simp only [loss, lostMatches, ↓reduceIte]
  simp only [M, Nat.cast_add] at hbound hsum
  linarith

lemma suffix_with_y {n k : ℕ} (hk : k + 6 ≤ n) {C : Finset ℕ} (hC : C ⊆ Ico k n) :
    loss n (suffix n k) (singletonColumn k) < loss n (suffix n k) ⟨C, true⟩ := by
  have hbal := suffix_balanced (show k ≤ n by omega)
  have hcard := parity_card (Ico k n)
  rw [Nat.card_Ico] at hcard
  unfold suffix
  rw [singleton_loss, Nat.card_Ico]
  by_cases hseven : k + 7 = n
  · have hs : matchWeight n k ≤ (n : ℤ) * (max C.card ((Ico k n).card - C.card) : ℕ) := by
      rw [Nat.card_Ico]
      have hmax : 4 ≤ max C.card (n - k - C.card) := by omega
      exact (weight_upper (show k < n by omega)).trans (by
        have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hmax)
          (show (0 : ℤ) ≤ n by positivity)
        rw [mul_comm]
        exact h)
    have hu : ∀ i ∈ Ico k n, matchWeight n k ≤ matchWeight n i := by
      intro i hi
      have hl := (mem_Ico.mp hi).1
      unfold matchWeight
      omega
    apply lt_of_lt_of_le _ (loss_lower hC (weight_pos n k).le hs hu)
    rw [show n - k = 7 by omega,
      show min (early (Ico k n)).card (late (Ico k n)).card = 3 by omega]
    unfold matchWeight
    norm_num
    omega
  · have hs : 3 * (n : ℤ) ≤ (n : ℤ) * (max C.card ((Ico k n).card - C.card) : ℕ) := by
      rw [Nat.card_Ico]
      have hmax : 3 ≤ max C.card (n - k - C.card) := by omega
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hmax) (by positivity)
    apply lt_of_lt_of_le _ (loss_lower hC (by positivity) hs (fun i _ => weight_lower n i))
    have hcount : (n - k : ℕ) + 3 ≤ 3 * min (early (Ico k n)).card (late (Ico k n)).card :=
      by omega
    have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcount)
      (show (0 : ℤ) ≤ n by positivity)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    have hstrict : (k : ℤ) + 1 < n := by omega
    unfold matchWeight
    linarith

theorem suffix_threshold {n k : ℕ} (hk : k + 6 ≤ n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = singletonColumn k := by
  have hm : k ∈ Ico k n := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have huniq : ∀ d, Valid (suffix n k) d → d ≠ singletonColumn k →
      loss n (suffix n k) (singletonColumn k) < loss n (suffix n k) d := by
    rintro ⟨C, _ | _⟩ hd hne
    · exact unique_without_y (by omega) hm (fun _ hi => (mem_Ico.mp hi).1)
        (fun _ hi => (mem_Ico.mp hi).2) hd hne
    · exact suffix_with_y hk hd.1
  constructor
  · intro hc
    by_contra hne
    exact (not_lt_of_ge (hc.2 _ (singleton_valid hm))) (huniq c hc.1 hne)
  · rintro rfl
    refine ⟨singleton_valid hm, ?_⟩
    intro d hd
    by_cases h : d = singletonColumn k
    · exact le_of_eq (congrArg _ h.symm)
    · exact (huniq d hd h).le

lemma exact_match {R C : Finset ℕ} (h : C ⊆ R) :
    (early R \ C) ∪ late C = ∅ ↔ C = early R := by
  constructor
  · intro he
    ext i
    have hm : i ∉ (early R \ C) ∪ late C := by simp [he]
    simp only [mem_union, mem_sdiff, late, early, mem_filter] at hm ⊢
    constructor
    · intro hi
      refine ⟨h hi, ?_⟩
      by_contra ho
      exact hm (.inr ⟨hi, by omega⟩)
    · intro hi
      by_contra hnot
      exact hm (.inl ⟨hi, hnot⟩)
  · rintro rfl
    have : late (early R) = ∅ := by
      ext i
      simp [early, late]
    simp [this]

lemma sum_weight_strict {n : ℕ} {R : Finset ℕ} (hR : R.Nonempty) :
    3 * (n : ℤ) * R.card < ∑ i ∈ R, matchWeight n i := by
  calc
    3 * (n : ℤ) * R.card = ∑ _i ∈ R, 3 * (n : ℤ) := by simp; ring
    _ < _ := sum_lt_sum_of_nonempty hR (fun i _ => by unfold matchWeight; omega)

lemma five_with_y {n : ℕ} {R C : Finset ℕ} (h : C ⊆ R) (hr : R.card = 5)
    (hp : 2 ≤ (early R).card) (hq : 2 ≤ (late R).card) (hne : C ≠ early R) :
    6 * (n : ℤ) < loss n ⟨R, 0⟩ ⟨C, true⟩ := by
  have hne' := ne_empty_iff_nonempty.mp (mt (exact_match h).mp hne)
  have hsum := sum_weight_strict (n := n) hne'
  have hm := mismatch_bound h
  have hc := card_le_card h
  have hn : 6 ≤ C.card * (R.card - C.card) + 3 * ((early R \ C) ∪ late C).card := by
    rw [hr] at hc hm ⊢
    rcases (show C.card = 0 ∨ C.card = 1 ∨ C.card = 2 ∨ C.card = 3 ∨ C.card = 4 ∨
        C.card = 5 by omega) with he|he|he|he|he|he <;> rw [he] <;> omega
  have hl := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn) (show (0 : ℤ) ≤ n by positivity)
  rw [Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_mul,
    Nat.cast_ofNat] at hl
  simp only [loss, lostMatches, ↓reduceIte]
  linarith

lemma five_without_y {n : ℕ} {R C : Finset ℕ} (hn : 0 < n)
    (h : C ⊆ R) (hr : R.card = 5) (hne : C.Nonempty) :
    6 * (n : ℤ) < loss n ⟨R, 0⟩ ⟨C, false⟩ := by
  by_cases hc : C.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hc
    change _ < loss n ⟨R, 0⟩ (singletonColumn i)
    rw [singleton_loss, hr]
    unfold matchWeight
    norm_num
    omega
  · have hcut := many_no_y_loss hn h (by have := card_pos.mpr hne; omega)
    rw [hr] at hcut
    norm_num at hcut
    omega

lemma five_sizes {n k : ℕ} (hk : k + 5 = n) :
    ((early (Ico k n)).card = 2 ∧ (late (Ico k n)).card = 3) ∨
    ((early (Ico k n)).card = 3 ∧ (late (Ico k n)).card = 2) := by
  have hb := suffix_balanced (show k ≤ n by omega)
  have hp := parity_card (Ico k n)
  rw [Nat.card_Ico] at hp
  omega

lemma five_cost {n k : ℕ} (hk : k + 5 = n) :
    loss n (suffix n k) ⟨early (Ico k n), true⟩ = 6 * (n : ℤ) := by
  have he := (exact_match (early_subset (Ico k n))).mpr rfl
  have hr : (Ico k n).card = 5 := by rw [Nat.card_Ico]; omega
  simp only [suffix, loss, lostMatches, ↓reduceIte, he, sum_empty, add_zero, hr]
  rcases five_sizes hk with h|h <;> rw [h.1] <;> push_cast <;> ring

theorem five_minimum {n k : ℕ} (hk : k + 5 = n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = ⟨early (Ico k n), true⟩ := by
  have hv : Valid (suffix n k) ⟨early (Ico k n), true⟩ :=
    ⟨early_subset _, .inr rfl, fun _ => by simp [suffix]⟩
  have huniq : ∀ d, Valid (suffix n k) d → d ≠ ⟨early (Ico k n), true⟩ →
      6 * (n : ℤ) < loss n (suffix n k) d := by
    have hr : (Ico k n).card = 5 := by rw [Nat.card_Ico]; omega
    have hb := five_sizes hk
    rintro ⟨C, _ | _⟩ hd hne
    · exact five_without_y (by omega) hd.1 hr (by simpa using hd.2.1)
    · exact five_with_y hd.1 hr (by omega) (by omega)
        (fun h => hne (congrArg (fun X => Column.mk X true) h))
  constructor
  · intro hc
    by_contra hne
    have h := hc.2 _ hv
    rw [five_cost hk] at h
    exact (not_lt_of_ge h) (huniq c hc.1 hne)
  · rintro rfl
    refine ⟨hv, ?_⟩
    intro d hd
    by_cases h : d = ⟨early (Ico k n), true⟩
    · exact le_of_eq (congrArg _ h.symm)
    · rw [five_cost hk]
      exact (huniq d hd h).le

end

end GreedyTrace
