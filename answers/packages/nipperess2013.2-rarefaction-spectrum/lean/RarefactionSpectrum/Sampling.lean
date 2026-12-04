import RarefactionSpectrum.Defs

namespace RarefactionSpectrum
open Finset

private theorem filter_avoids {α : Type*} [DecidableEq α]
    (U A : Finset α) (m : ℕ) :
    (U.powersetCard m).filter (fun S => Disjoint S A) = (U \ A).powersetCard m := by
  ext S
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  tauto

private theorem sum_absent {α : Type*} [DecidableEq α]
    (U A : Finset α) (hA : A ⊆ U) (m : ℕ) :
    (∑ S ∈ U.powersetCard m, if Disjoint S A then (1 : ℝ) else 0) =
      ((U.card-A.card).choose m : ℝ) := by
  rw [sum_boole, filter_avoids, card_powersetCard, card_sdiff_of_subset hA]

private theorem hit_eq_one_sub_absent {α : Type*} [DecidableEq α]
    (A S : Finset α) : hit A S = 1 - (if Disjoint S A then (1 : ℝ) else 0) := by
  by_cases h : Disjoint S A <;> simp [hit, h]

private theorem hit_both_eq {α : Type*} [DecidableEq α]
    (U A S : Finset α) (hSU : S ⊆ U) (hS : S.Nonempty) :
    hit A S * hit (U \ A) S =
      1 - (if Disjoint S A then (1 : ℝ) else 0) -
        (if Disjoint S (U \ A) then (1 : ℝ) else 0) := by
  have hnot : ¬(Disjoint S A ∧ Disjoint S (U \ A)) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := hS
    by_cases hxA : x ∈ A
    · exact disjoint_left.mp h₁ hx hxA
    · exact disjoint_left.mp h₂ hx (mem_sdiff.mpr ⟨hSU hx, hxA⟩)
  by_cases h₁ : Disjoint S A <;> by_cases h₂ : Disjoint S (U \ A)
  · exact False.elim (hnot ⟨h₁, h₂⟩)
  · simp [hit, h₁, h₂]
  · simp [hit, h₁, h₂]
  · simp [hit, h₁, h₂]

/-- Proposition 1, rooted part: derive the known forward formula from actual subsets. -/
theorem expected_rooted {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hA : ∀ e ∈ E, A e ⊆ U) (m : ℕ) (hm : m ≤ U.card) :
    sampleMean U m (rootedPD E A length) =
      ∑ e ∈ E, length e * rootedKernel U.card (A e).card m := by
  have hd : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  unfold sampleMean rootedPD
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro e he
  simp_rw [hit_eq_one_sub_absent]
  rw [← mul_sum, mul_div_assoc, sum_sub_distrib, sum_absent U (A e) (hA e he)]
  simp only [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self hd]
  rfl

/-- Proposition 1, unrooted part. The positivity of m prevents counting the empty subset twice. -/
theorem expected_unrooted {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hA : ∀ e ∈ E, A e ⊆ U) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ U.card) :
    sampleMean U m (unrootedPD U E A length) =
      ∑ e ∈ E, length e * unrootedKernel U.card (A e).card m := by
  have hd : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  unfold sampleMean unrootedPD
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro e he
  have hsum : (∑ S ∈ U.powersetCard m,
      length e * (hit (A e) S * hit (U \ A e) S)) =
      ∑ S ∈ U.powersetCard m, length e *
        (1 - (if Disjoint S (A e) then (1 : ℝ) else 0) -
          (if Disjoint S (U \ A e) then (1 : ℝ) else 0)) := by
    apply sum_congr rfl
    intro S hS
    have hs := mem_powersetCard.mp hS
    have hn : S.Nonempty := card_pos.mp (by omega)
    rw [hit_both_eq U (A e) S hs.1 hn]
  rw [hsum, ← mul_sum, mul_div_assoc]
  rw [sum_sub_distrib, sum_sub_distrib,
    sum_absent U (A e) (hA e he), sum_absent U (U \ A e) sdiff_subset]
  have hac := card_le_card (hA e he)
  rw [card_sdiff_of_subset (hA e he), Nat.sub_sub_self hac]
  simp only [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  rw [sub_div, sub_div, div_self hd]
  simp only [unrootedKernel, if_neg hm0.ne']
  ring

theorem sum_grouped {ε : Type*} (E : Finset ε) (index : ε → ℕ)
    (length : ε → ℝ) (n : ℕ) (hindex : ∀ e ∈ E, index e < n) (f : ℕ → ℝ) :
    (∑ c ∈ range n, grouped E index length c * f c) =
      ∑ e ∈ E, length e * f (index e) := by
  calc
    _ = ∑ c ∈ range n, ∑ e ∈ E with index e = c, length e * f (index e) := by
      apply sum_congr rfl
      intro c hc
      rw [grouped, sum_mul]
      apply sum_congr rfl
      intro e he
      rw [(mem_filter.mp he).2]
    _ = _ := sum_fiberwise_of_maps_to (fun e he => mem_range.mpr (hindex e he)) _

/-- Proposition 2: the rooted expectation factors through its active snip spectrum. -/
theorem rooted_sample_spectrum {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hA : ∀ e ∈ E, A e ⊆ U ∧ (A e).Nonempty)
    (m : ℕ) (hm : m ≤ U.card) :
    sampleMean U m (rootedPD E A length) =
      rootedCurve U.card (rootedSpectrum U E A length) m := by
  rw [expected_rooted U E A length (fun e he => (hA e he).1) m hm]
  unfold rootedCurve rootedSpectrum
  rw [sum_grouped E (fun e => U.card-(A e).card) length U.card]
  · rfl
  · intro e he
    have hp := card_pos.mpr (hA e he).2
    have hle := card_le_card (hA e he).1
    omega

private theorem kernel_min (N a m : ℕ) (ha : a ≤ N) :
    unrootedKernel N (min a (N-a)) m = unrootedKernel N a m := by
  by_cases hh : a ≤ N-a
  · rw [min_eq_left hh]
  · rw [min_eq_right (by omega), unrootedKernel, unrootedKernel, Nat.sub_sub_self ha]
    split_ifs <;> ring

/-- Proposition 2: smaller-side aggregation is exactly the information passed to unrooted means. -/
theorem unrooted_sample_spectrum {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (h : ℕ) (hA : ∀ e ∈ E, A e ⊆ U ∧ (A e).Nonempty ∧ (U \ A e).Nonempty)
    (hbound : ∀ e ∈ E, min (A e).card (U.card-(A e).card) ≤ h)
    (m : ℕ) (hm0 : 0 < m) (hm : m ≤ U.card) :
    sampleMean U m (unrootedPD U E A length) =
      unrootedCurve U.card h (unrootedSpectrum U E A length) m := by
  have hpos : ∀ e ∈ E, 0 < min (A e).card (U.card-(A e).card) := by
    intro e he
    have h₁ := card_pos.mpr (hA e he).2.1
    have h₂ := card_pos.mpr (hA e he).2.2
    rw [card_sdiff_of_subset (hA e he).1] at h₂
    exact lt_min h₁ h₂
  rw [expected_unrooted U E A length (fun e he => (hA e he).1) m hm0 hm]
  unfold unrootedCurve unrootedSpectrum
  rw [sum_grouped E (fun e => min (A e).card (U.card-(A e).card)-1) length h]
  · apply sum_congr rfl
    intro e he
    have hh : min (A e).card (U.card-(A e).card)-1+1 =
        min (A e).card (U.card-(A e).card) := by
      have := hpos e he
      omega
    rw [hh, kernel_min U.card (A e).card m (card_le_card (hA e he).1)]
  · intro e he
    have := hpos e he
    have := hbound e he
    omega

/-- Every positive smaller-side spectrum is realized by nested cuts on one marked path.
The first h marks are separated; the remaining N-h marks share its proximal endpoint. -/
theorem marked_path_curve (N h : ℕ) (w : ℕ → ℝ) (hN : h ≤ N)
    (m : ℕ) (hm0 : 0 < m) (hm : m ≤ N) :
    sampleMean (range N) m
      (unrootedPD (range N) (range h) (fun c => range (c+1)) w) =
      unrootedCurve N h w m := by
  have hA : ∀ c ∈ range h, range (c+1) ⊆ range N := by
    intro c hc
    apply range_mono
    have := mem_range.mp hc
    omega
  simpa only [card_range, unrootedCurve] using
    expected_unrooted (range N) (range h) (fun c => range (c+1)) w hA m hm0
      (by simpa using hm)

end RarefactionSpectrum
