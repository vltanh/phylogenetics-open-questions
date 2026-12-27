import Mathlib

set_option autoImplicit false

namespace RootOptimization

/-- A median with nonempty incident leaf sets separates at least n minus two triplets. -/
theorem median_product_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a + b + c - 2 ≤ a * b * c := by
  have step (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : x + y ≤ x * y + 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hx)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hy)
    nlinarith
  have := step a b ha hb
  have := step (a*b) c (Nat.mul_pos ha hb) hc
  omega

/-- One of the selected gene roots witnesses a small total distance to the profile. -/
theorem anchor_radius {ι : Type} (loci : Finset ι) (hne : loci.Nonempty)
    (cost : ι → ℕ) (dist : ι → ι → ℕ)
    (htri : ∀ i ∈ loci, ∀ j ∈ loci, dist i j ≤ cost i + cost j) :
    ∃ i ∈ loci, ∑ j ∈ loci, dist i j ≤ 2 * ∑ j ∈ loci, cost j := by
  obtain ⟨i, hi, hb⟩ := loci.exists_min_image cost hne
  refine ⟨i, hi, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by
    have := htri i hi j hj
    have := hb j hj
    omega

/-- Each deviation from a nearest edge costs at least half the separation. -/
theorem deviation_budget {ι : Type} (jobs : Finset ι) (K sep : ℕ)
    (near chosen : ι → ℕ)
    (hmin : ∀ i ∈ jobs, near i ≤ chosen i)
    (hsep : ∀ i ∈ jobs, sep ≤ near i + chosen i)
    (hcost : ∑ i ∈ jobs, chosen i ≤ 2*K) :
    jobs.card * sep ≤ 4*K := by
  calc
    _ = ∑ _i ∈ jobs, sep := by simp
    _ ≤ ∑ i ∈ jobs, 2 * chosen i := Finset.sum_le_sum fun i hi => by
      have := hmin i hi
      have := hsep i hi
      omega
    _ ≤ _ := by rw [← Finset.mul_sum]; omega

/-- Centered orthogonal samples contribute only their diagonal energies. -/
theorem sample_energy {ι Ω : Type} (draws : Finset ι) (seeds : Finset Ω)
    (x : ι → Ω → ℝ)
    (horth : ∀ i ∈ draws, ∀ j ∈ draws, i ≠ j → ∑ w ∈ seeds, x i w * x j w = 0) :
    ∑ w ∈ seeds, (∑ i ∈ draws, x i w)^2 =
      ∑ i ∈ draws, ∑ w ∈ seeds, (x i w)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i hi]
  exact fun j hj hji => horth j hj i hi hji

/-- Compare the chosen root with a representative near an optimum. -/
theorem proxy_regret (δ opt proxy chosen estProxy estChosen : ℝ)
    (hd : 0 < δ) (hcover : opt ≤ proxy + δ) (hpick : estProxy ≤ estChosen) :
    2 * δ * (opt - chosen) ≤
      4 * δ^2 + (estProxy - proxy)^2 + (estChosen - chosen)^2 := by
  nlinarith [sq_nonneg (δ + (estProxy - proxy)), sq_nonneg (δ - (estChosen - chosen))]

/-- An error budget for the entire representative table gives a common seed. -/
theorem common_sample {Ω : Type} (seeds : Finset Ω) (hne : seeds.Nonempty)
    (loss energy : Ω → ℝ) (δ m : ℝ) (hd : 0 < δ)
    (hreg : ∀ w ∈ seeds, 2 * δ * loss w ≤ 4 * m * δ^2 + 2 * energy w)
    (hbudget : ∑ w ∈ seeds, energy w ≤ ∑ _w ∈ seeds, m * δ^2) :
    ∃ w ∈ seeds, loss w ≤ 3 * m * δ := by
  obtain ⟨w, hw, he⟩ := seeds.exists_min_image energy hne
  have hb : energy w ≤ m * δ^2 := by
    by_contra! h
    exact (not_lt.mpr hbudget) (Finset.sum_lt_sum_of_nonempty hne fun i hi => lt_of_lt_of_le h (he i hi))
  refine ⟨w, hw, ?_⟩
  apply le_of_mul_le_mul_left _ hd
  nlinarith [hreg w hw]

end RootOptimization
