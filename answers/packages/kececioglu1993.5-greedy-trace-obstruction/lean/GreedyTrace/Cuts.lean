module

public import GreedyTrace.Numeric

@[expose] public section
namespace GreedyTrace

open Finset
open scoped BigOperators

lemma singleton_valid {R : Finset ℕ} {i : ℕ} (hi : i ∈ R) :
    Valid ⟨R, 0⟩ (singletonColumn i) := by
  simp [Valid, singletonColumn, hi]

lemma singleton_loss (n i : ℕ) (R : Finset ℕ) :
    loss n ⟨R, 0⟩ (singletonColumn i) =
      (n : ℤ) * ((R.card : ℤ) - 1) + matchWeight n i := by
  simp [loss, lostMatches, singletonColumn]

lemma singleton_loss_upper {n i : ℕ} (R : Finset ℕ) (hi : i < n) :
    loss n ⟨R, 0⟩ (singletonColumn i) ≤ (n : ℤ) * ((R.card : ℤ) + 3) := by
  rw [singleton_loss]
  have h := weight_upper hi
  nlinarith

lemma many_no_y_loss {n : ℕ} {R C : Finset ℕ} (hn : 0 < n)
    (hC : C ⊆ R) (hc : 2 ≤ C.card) :
    (n : ℤ) * ((R.card : ℤ) + 3) < loss n ⟨R, 0⟩ ⟨C, false⟩ := by
  have hcr := card_le_card hC
  have hnum := no_y_cut_bound (R.card : ℤ) (C.card : ℤ)
    (by exact_mod_cast hc) (by exact_mod_cast hcr)
  have hmul := mul_lt_mul_of_pos_left hnum (show 0 < (n : ℤ) by exact_mod_cast hn)
  have hsum := sum_weight_lower n C
  simp only [loss, lostMatches, ↓reduceIte, Bool.false_eq_true] at *
  nlinarith

lemma with_y_loss {n : ℕ} {R C : Finset ℕ} (hn : 0 < n) (hC : C ⊆ R)
    (hp : 5 ≤ (early R).card) (hq : 5 ≤ (late R).card)
    (hpq : (early R).card ≤ (late R).card + 1)
    (hqp : (late R).card ≤ (early R).card + 1) :
    (n : ℤ) * ((R.card : ℤ) + 3) < loss n ⟨R, 0⟩ ⟨C, true⟩ := by
  have hs := card_le_card (early_mono hC)
  have ht := card_le_card (late_mono hC)
  have hrect := rectangle_cut_bound ((early R).card : ℤ) ((late R).card : ℤ)
    ((early C).card : ℤ) ((late C).card : ℤ)
    (by exact_mod_cast hp) (by exact_mod_cast hq)
    (by exact_mod_cast hpq) (by exact_mod_cast hqp)
    (by positivity) (by exact_mod_cast hs) (by positivity) (by exact_mod_cast ht)
  have hR : ((early R).card : ℤ) + ((late R).card : ℤ) = (R.card : ℤ) := by
    exact_mod_cast parity_card R
  have hCcard : ((early C).card : ℤ) + ((late C).card : ℤ) = (C.card : ℤ) := by
    exact_mod_cast parity_card C
  have hlost : (((early R \ C) ∪ late C).card : ℤ) + ((early C).card : ℤ) =
      ((early R).card : ℤ) + ((late C).card : ℤ) := by
    exact_mod_cast lost_count hC
  have hsum := sum_weight_lower n ((early R \ C) ∪ late C)
  have hcount : (((early R \ C) ∪ late C).card : ℤ) =
      ((early R).card : ℤ) - ((early C).card : ℤ) + ((late C).card : ℤ) := by omega
  have hnum : (R.card : ℤ) + 3 <
      (C.card : ℤ) * ((R.card : ℤ) - (C.card : ℤ)) +
        3 * (((early R \ C) ∪ late C).card : ℤ) := by
    rw [← hR, ← hCcard, hcount]
    convert hrect using 1
    ring
  have hmul := mul_lt_mul_of_pos_left hnum (show 0 < (n : ℤ) by exact_mod_cast hn)
  simp only [loss, lostMatches, ↓reduceIte] at *
  nlinarith

lemma unique_without_y {n k : ℕ} {R : Finset ℕ} (hn : 0 < n)
    (hk : k ∈ R) (hmin : ∀ i ∈ R, k ≤ i) (hmax : ∀ i ∈ R, i < n)
    {C : Finset ℕ} (hv : Valid ⟨R, 0⟩ ⟨C, false⟩)
    (hne : (⟨C, false⟩ : Column) ≠ singletonColumn k) :
    loss n ⟨R, 0⟩ (singletonColumn k) < loss n ⟨R, 0⟩ ⟨C, false⟩ := by
  have hkBound := singleton_loss_upper R (hmax k hk)
  have hnon : C.Nonempty := by simpa using hv.2.1
  have hpos := card_pos.mpr hnon
  by_cases hc : C.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hc
    have hi : i ∈ R := hv.1 (by simp)
    have hik : i ≠ k := by
      intro heq
      subst i
      exact hne rfl
    have hki : k < i := by have h := hmin i hi; omega
    change loss n ⟨R, 0⟩ (singletonColumn k) <
      loss n ⟨R, 0⟩ (singletonColumn i)
    simp only [singleton_loss]
    have hw : matchWeight n k < matchWeight n i := weight_strict hki
    omega
  · have htwo : 2 ≤ C.card := by omega
    exact lt_of_le_of_lt hkBound (many_no_y_loss hn hv.1 htwo)

theorem unique_minimum {n k : ℕ} {R : Finset ℕ} (hn : 0 < n)
    (hk : k ∈ R) (hmin : ∀ i ∈ R, k ≤ i) (hmax : ∀ i ∈ R, i < n)
    (hp : 5 ≤ (early R).card) (hq : 5 ≤ (late R).card)
    (hpq : (early R).card ≤ (late R).card + 1)
    (hqp : (late R).card ≤ (early R).card + 1) :
    ∀ c, Valid ⟨R, 0⟩ c → c ≠ singletonColumn k →
      loss n ⟨R, 0⟩ (singletonColumn k) < loss n ⟨R, 0⟩ c := by
  intro c hv hne
  have hkBound := singleton_loss_upper R (hmax k hk)
  rcases c with ⟨C, b⟩
  cases b with
  | true =>
    exact lt_of_le_of_lt hkBound (with_y_loss hn hv.1 hp hq hpq hqp)
  | false =>
    exact unique_without_y hn hk hmin hmax hv hne

theorem minimum_iff_singleton {n k : ℕ} {R : Finset ℕ} (hn : 0 < n)
    (hk : k ∈ R) (hmin : ∀ i ∈ R, k ≤ i) (hmax : ∀ i ∈ R, i < n)
    (hp : 5 ≤ (early R).card) (hq : 5 ≤ (late R).card)
    (hpq : (early R).card ≤ (late R).card + 1)
    (hqp : (late R).card ≤ (early R).card + 1) (c : Column) :
    Minimum n ⟨R, 0⟩ c ↔ c = singletonColumn k := by
  have huniq := unique_minimum hn hk hmin hmax hp hq hpq hqp
  constructor
  · intro hc
    by_contra hne
    have hlt := huniq c hc.1 hne
    have hle := hc.2 (singletonColumn k) (singleton_valid hk)
    omega
  · rintro rfl
    refine ⟨singleton_valid hk, ?_⟩
    intro d hd
    by_cases heq : d = singletonColumn k
    · simp [heq]
    · exact (huniq d hd heq).le

end GreedyTrace
