import StiefelContainment.Defs

namespace StiefelContainment

variable {E : Type*} [DecidableEq E]

theorem exists_abs_bound {I : Type*} [Fintype I] (f : I → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |f i| ≤ B := by
  classical
  refine ⟨∑ i, |f i|, Finset.sum_nonneg (fun i _ ↦ abs_nonneg (f i)), ?_⟩
  intro i
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i)

theorem exists_minor_bound [Fintype E] (r : ℕ) (q : Finset E → ℝ) :
    ∃ B : ℝ, MinorBound r q B := by
  obtain ⟨B, hB, hb⟩ := exists_abs_bound q
  exact ⟨B, hB, fun I _ ↦ hb I⟩

theorem linear_space_translate {r : ℕ} {q : Finset E → ℝ} {x : E → ℝ}
    (hx : InLinearSpace r q x) (c : ℝ) :
    InLinearSpace r q (fun i ↦ x i + c) := by
  intro J hJ i hi
  obtain ⟨j, hj, hne, hle⟩ := hx J hJ i hi
  refine ⟨j, hj, hne, ?_⟩
  linarith

/-- The construction is finite and satisfies every actual circuit inequality. -/
theorem cofactor_in_linear_space {r : ℕ} {q : Finset E → ℝ}
    (hq : FinitePlucker r q) (S : Finset E) (hS : S.card + 1 = r)
    {B : ℝ} (hB : MinorBound r q B) :
    InLinearSpace r q (cofactorPoint q S B) := by
  intro J hJ i hi
  by_cases hiS : i ∈ S
  · obtain ⟨j, hj, hjS⟩ : ∃ j, j ∈ J ∧ j ∉ S := by
      by_contra h
      have hsub : J ⊆ S := by
        intro j hj
        by_contra hjS
        exact h ⟨j, hj, hjS⟩
      have hcard := Finset.card_le_card hsub
      omega
    have hne : j ≠ i := by
      intro h
      apply hjS
      simpa [h] using hiS
    have hIi : (J.erase i).card = r := by
      have := Finset.card_erase_add_one hi
      omega
    have hIj : (J.erase j).card = r := by
      have := Finset.card_erase_add_one hj
      omega
    have hSj : (insert j S).card = r := by
      rw [Finset.card_insert_of_notMem hjS]
      exact hS
    have bi := (abs_le.mp (hB.2 _ hIi)).2
    have bj := (abs_le.mp (hB.2 _ hIj)).1
    have bs := (abs_le.mp (hB.2 _ hSj)).1
    refine ⟨j, hj, hne, ?_⟩
    simp only [cofactorPoint, if_pos hiS, if_neg hjS]
    linarith
  · obtain ⟨j, hj, hne, hle⟩ :=
      hq S J hS hJ i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩)
    have hjJ := (Finset.mem_sdiff.mp hj).1
    have hjS := (Finset.mem_sdiff.mp hj).2
    refine ⟨j, hjJ, hne, ?_⟩
    simpa only [cofactorPoint, if_neg hiS, if_neg hjS, add_comm] using hle

/-- A cocircuit support meeting one constraint in exactly one coordinate
produces a finite violating point. -/
theorem cofactor_violates_triple {r : ℕ} {q : Finset E → ℝ}
    (S : Finset E) (hS : S.card + 1 = r) {B : ℝ} (hB : MinorBound r q B)
    (T : Triple E) (h₁ : T.first ∈ S) (h₂ : T.second ∈ S) (h₃ : T.third ∉ S) :
    ¬SatisfiesTriple T (cofactorPoint q S B) := by
  have hc : (insert T.third S).card = r := by
    rw [Finset.card_insert_of_notMem h₃]
    exact hS
  have hb := (abs_le.mp (hB.2 _ hc)).1
  intro h
  have ht := h.2.2
  simp only [cofactorPoint, if_pos h₁, if_pos h₂, if_neg h₃, max_self] at ht
  have hb0 := hB.1
  linarith

theorem exists_obstruction_support [Fintype E] {r : ℕ}
    (hr : 3 ≤ r) (hrE : r ≤ Fintype.card E) (T : Triple E) :
    ∃ S : Finset E, S.card + 1 = r ∧ T.first ∈ S ∧ T.second ∈ S ∧ T.third ∉ S := by
  classical
  let seed : Finset E := {T.first, T.second}
  let available : Finset E := Finset.univ.erase T.third
  have hseed : seed ⊆ available := by
    intro i hi
    simp only [seed, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [available, T.first_ne_third]
    · simp [available, T.second_ne_third]
  have hseedcard : seed.card = 2 := by
    simp [seed, T.first_ne_second]
  have havailcard : available.card = Fintype.card E - 1 := by
    simp [available]
  obtain ⟨S, hs, ha, hc⟩ := Finset.exists_subsuperset_card_eq hseed
    (show seed.card ≤ r - 1 by omega)
    (show r - 1 ≤ available.card by omega)
  refine ⟨S, by omega, hs (by simp [seed]), hs (by simp [seed]), ?_⟩
  intro ht
  have := ha ht
  simpa [available] using this

/-- Any finite rank at least three tropical linear space violates every
nonempty family of three-coordinate ultrametric constraints. -/
theorem rank_ge_three_not_contained [Fintype E] {K : Type*}
    (C : K → Triple E) (t : K) {r : ℕ} {q : Finset E → ℝ}
    (hr : 3 ≤ r) (hrE : r ≤ Fintype.card E) (hq : FinitePlucker r q) :
    ∃ x : E → ℝ, InLinearSpace r q x ∧ ¬InTripleSpace C x := by
  obtain ⟨S, hS, h₁, h₂, h₃⟩ := exists_obstruction_support hr hrE (C t)
  obtain ⟨B, hB⟩ := exists_minor_bound r q
  refine ⟨cofactorPoint q S B, cofactor_in_linear_space hq S hS hB, ?_⟩
  intro hx
  exact cofactor_violates_triple S hS hB (C t) h₁ h₂ h₃ (hx t)

end StiefelContainment
