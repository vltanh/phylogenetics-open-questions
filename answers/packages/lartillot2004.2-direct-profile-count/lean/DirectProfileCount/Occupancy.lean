module

public import DirectProfileCount.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset

namespace DirectProfileCount

private theorem rising_pos {gamma : ℝ} (hg : 0 < gamma) (n : ℕ) :
    0 < rising gamma n := by
  unfold rising
  exact prod_pos (fun j _ => by positivity)

private theorem partitionWeight_pos {gamma : ℝ} (hg : 0 < gamma) {n : ℕ}
    (z : Labeling n) : 0 < partitionWeight gamma z := by
  exact prod_pos (fun j _ => rising_pos hg _)

private theorem exists_canonical_with_degree (n h : ℕ) (h0 : 1 ≤ h) (hn : h ≤ n) :
    ∃ z : Labeling n, canonical z ∧ (labelsUsed z).card = h := by
  let zero : Fin n := ⟨0, by omega⟩
  let z : Labeling n := fun i => if i.val < h then i else zero
  have hz (i : Fin n) (hi : i.val < h) : z i = i := ite_eq_left hi
  have hz0 : z zero = zero := hz zero (by change 0 < h; omega)
  refine ⟨z, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < h
    · simp [hz i hi]
    · have hi0 : z i = zero := ite_eq_right hi
      exact ⟨by rw [hi0, hz0], by change (z i).val ≤ i.val; simp [hi0, zero]⟩
  · have hmap : labelsUsed z = (univ : Finset (Fin h)).map (Fin.castLEEmb hn) := by
      ext j
      simp only [labelsUsed, mem_image, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨i, rfl⟩
        have hj : (z i).val < h := by
          by_cases hi : i.val < h
          · simpa [hz i hi] using hi
          · rw [show z i = zero from ite_eq_right hi]
            change 0 < h
            omega
        exact ⟨⟨(z i).val, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.castLE hn i, hz _ i.isLt⟩
    rw [hmap, card_map, card_univ, Fintype.card_fin]

private theorem countWeight_pos {gamma : ℝ} (hg : 0 < gamma) {n h : ℕ}
    (h0 : 1 ≤ h) (hn : h ≤ n) : 0 < countWeight gamma n h := by
  classical
  obtain ⟨z, hcanon, hcard⟩ := exists_canonical_with_degree n h h0 hn
  unfold countWeight
  exact sum_pos' (fun z _ => (partitionWeight_pos hg z).le)
    ⟨z, mem_filter.mpr ⟨mem_univ _, hcanon, hcard⟩, partitionWeight_pos hg z⟩

theorem direct_occupied_law (gamma : ℝ) (n h : ℕ) (target : ℕ → ℝ)
    (hg : 0 < gamma) (h0 : 1 ≤ h) (hn : h ≤ n) :
    occupiedDegreeMass gamma target n h = target h := by
  classical
  unfold occupiedDegreeMass
  rw [← sum_filter]
  trans ∑ z ∈ univ.filter (fun labels : Labeling n =>
    canonical labels ∧ (labelsUsed labels).card = h),
    (target h / countWeight gamma n h) * partitionWeight gamma z
  · apply sum_congr rfl
    intro z hz
    rw [occupiedMass, (mem_filter.mp hz).2.2]
  · rw [← mul_sum]
    change target h / countWeight gamma n h * countWeight gamma n h = target h
    exact div_mul_cancel₀ _ (countWeight_pos hg h0 hn).ne'

theorem capacity_triangle (gamma : ℝ) (n k : ℕ)
    (hg : 0 < gamma) (h0 : 1 ≤ k) (hk : k ≤ n) :
    0 < occupiedFromCapacity gamma n k k ∧
      (∀ h > k, occupiedFromCapacity gamma n h k = 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
  have hfall : 0 < falling k k := by
    unfold falling
    exact prod_pos (fun j hj => by
      have : j < k := mem_range.mp hj
      exact_mod_cast Nat.sub_pos_of_lt this)
  refine ⟨div_pos (mul_pos hfall (countWeight_pos hg h0 hk))
    (rising_pos (mul_pos hg hk0) n), ?_⟩
  intro h hlt
  have hzero : falling k h = 0 := by
    unfold falling
    exact prod_eq_zero (mem_range.mpr hlt) (by simp)
  simp [occupiedFromCapacity, hzero]

theorem capacity_one_occupied_positive (gamma : ℝ) (n k : ℕ)
    (hg : 0 < gamma) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 < occupiedFromCapacity gamma n 1 k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfall : 0 < falling k 1 := by simpa [falling, Finset.prod_range_succ] using hk0
  exact div_pos (mul_pos hfall (countWeight_pos hg (le_refl _) hn))
    (rising_pos (mul_pos hg hk0) n)

end DirectProfileCount
