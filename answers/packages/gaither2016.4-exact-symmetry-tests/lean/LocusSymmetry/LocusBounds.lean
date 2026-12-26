import LocusSymmetry.Patterns

noncomputable section
open scoped Classical
open scoped BigOperators
namespace LocusSymmetry

/-- A representative site has exactly one nonzero contrast coordinate. -/
theorem siteContrast_representative_l1 {k : ℕ} (p : Coord k) :
    (∑ q : Coord k, |siteContrast p.val q|) = 1 := by
  calc
    _ = ∑ q : Coord k, if p = q then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [siteContrast_representative]
      split_ifs <;> norm_num
    _ = 1 := by simp

/-- A site contributes at most one unit to the contrast vector's total absolute value. -/
theorem siteContrast_l1_le_one {k : ℕ} (x : Site k) :
    (∑ q : Coord k, |siteContrast x q|) ≤ 1 := by
  rcases x with ⟨a, b, c, d⟩
  rcases lt_trichotomy c d with h | h | h
  · let p : Coord k := ⟨(a, b, c, d), h⟩
    change (∑ q : Coord k, |siteContrast p.val q|) ≤ 1
    exact le_of_eq (siteContrast_representative_l1 p)
  · subst d
    have he : swapSite (a,b,c,c) = (a,b,c,c) := rfl
    simp [siteContrast, he]
  · let p : Coord k := ⟨(a, b, d, c), h⟩
    change (∑ q : Coord k, |siteContrast (swapSite p.val) q|) ≤ 1
    simp_rw [siteContrast_swap, abs_neg]
    exact le_of_eq (siteContrast_representative_l1 p)

/-- The sum of absolute locus contrasts is bounded by the locus length. -/
theorem locusContrast_l1_le_length {k m : ℕ} (x : Locus k m) :
    (∑ q : Coord k, |locusContrast x q|) ≤ (m : ℤ) := by
  calc
    _ ≤ ∑ q : Coord k, ∑ j : Fin m, |siteContrast (x j) q| := by
      apply Finset.sum_le_sum
      intro q hq
      exact Finset.abs_sum_le_sum_abs (fun j => siteContrast (x j) q) Finset.univ
    _ = ∑ j : Fin m, ∑ q : Coord k, |siteContrast (x j) q| := Finset.sum_comm
    _ ≤ ∑ _j : Fin m, (1 : ℤ) :=
      Finset.sum_le_sum (fun j hj => siteContrast_l1_le_one (x j))
    _ = (m : ℤ) := by simp

/-- Squared Euclidean energy of one actual locus is at most its squared length. -/
theorem locusContrast_energy_le_length_sq {k m : ℕ} (x : Locus k m) :
    (∑ q : Coord k, (locusContrast x q : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
  have hsum : (∑ q : Coord k, |(locusContrast x q : ℝ)|) ≤ (m : ℝ) := by
    exact_mod_cast locusContrast_l1_le_length x
  have hnonneg : 0 ≤ ∑ q : Coord k, |(locusContrast x q : ℝ)| :=
    Finset.sum_nonneg (fun q hq => abs_nonneg _)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsquare : (∑ q : Coord k, |(locusContrast x q : ℝ)|) ^ 2 ≤ (m : ℝ) ^ 2 := by
    exact (sq_le_sq₀ hnonneg hm).2 hsum
  have henergy : (∑ q : Coord k, (locusContrast x q : ℝ) ^ 2) ≤
      (∑ q : Coord k, |(locusContrast x q : ℝ)|) ^ 2 := by
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun q : Coord k => |(locusContrast x q : ℝ)|)
        (fun q hq => abs_nonneg _))
  exact henergy.trans hsquare

/-- An alignment's energy is bounded by the sum of its squared locus lengths. -/
theorem alignmentEnergy_le_sum_length_sq {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    matrixEnergy (fun i q => (locusContrast (x i) q : ℝ)) ≤
      ∑ i, (lengths i : ℝ) ^ 2 := by
  exact Finset.sum_le_sum (fun i hi => locusContrast_energy_le_length_sq (x i))

/-- A common length bound supplies a deterministic energy bound for every alignment. -/
theorem alignmentEnergy_le_card_mul_bound_sq {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) (b : ℝ)
    (hb : 0 ≤ b) (hlength : ∀ i, (lengths i : ℝ) ≤ b) :
    matrixEnergy (fun i q => (locusContrast (x i) q : ℝ)) ≤
      (Fintype.card L : ℝ) * b ^ 2 := by
  calc
    _ ≤ ∑ i, (lengths i : ℝ) ^ 2 := alignmentEnergy_le_sum_length_sq x
    _ ≤ ∑ _i : L, b ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h0 : 0 ≤ (lengths i : ℝ) := Nat.cast_nonneg _
      exact (sq_le_sq₀ h0 hb).2 (hlength i)
    _ = (Fintype.card L : ℝ) * b ^ 2 := by simp

end LocusSymmetry
