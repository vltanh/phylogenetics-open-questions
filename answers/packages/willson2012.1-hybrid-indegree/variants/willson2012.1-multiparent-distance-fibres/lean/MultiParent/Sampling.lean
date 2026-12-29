module

public import MultiParent.Fibres

@[expose] public section
namespace MultiParent

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

theorem probabilities_unique_of_sampling (P : Parameters I C) (hP : Valid P)
    (hC : (Finset.univ \ C).card ≤ 1) (q : I → ℝ) (hq : ProbabilityFiber P q) :
    q = P.prob := by
  funext i
  by_cases hi : i ∈ C
  · exact hq.2.2.1 i hi
  have hrest (j : I) (hji : j ≠ i) : q j = P.prob j := by
    apply hq.2.2.1
    by_contra hj
    have heq : j = i := (Finset.card_le_one.mp hC) j (by simp [hj]) i (by simp [hi])
    exact hji heq
  have hsum : (∑ j, (q j - P.prob j)) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2.1, hP.2.2.2.2.2.2]
    ring
  have honly : (∑ j, (q j - P.prob j)) = q i - P.prob i := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      rw [hrest j hji]
      ring
    · simp
  linarith

theorem identifiable_of_sampling [Nontrivial I] (P : Parameters I C) (hP : Valid P)
    (hC : (Finset.univ \ C).card ≤ 1) : Identifiable P := by
  intro Q hQ hD
  have hf := (complete_fiber P hP Q).mp ⟨hQ, hD⟩
  have hp := probabilities_unique_of_sampling P hP hC Q.prob hf.1
  rw [hp, reparameterize_self P hP] at hf
  exact hf.2.symm

omit [DecidableEq I] in
theorem lower_lt_probability (P : Parameters I C) (hP : Valid P) (i : I) :
    mass P i / total P i < P.prob i := by
  apply (div_lt_iff₀ (total_pos P hP i)).mpr
  simpa only [mul_comm] using (self_in_fiber P hP).2.2.2 i

theorem sum_shift (p : I → ℝ) (i j : I) (δ : ℝ) :
    (∑ k, shift p i j δ k) = ∑ k, p k := by
  simp [shift, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- An interval of probability transfers preserves the complete observed distance matrix. -/
theorem transfer_in_fiber (P : Parameters I C) (hP : Valid P)
    (i j : I) (hij : i ≠ j) (hi : i ∉ C) (hj : j ∉ C)
    (δ : ℝ) (hδ : 0 < δ)
    (hδj : δ < P.prob j - mass P j / total P j) :
    ProbabilityFiber P (shift P.prob i j δ) := by
  have hlower : 0 < mass P j / total P j :=
    div_pos (mass_pos P hP j) (total_pos P hP j)
  have hjpos : 0 < P.prob j - δ := by linarith
  have hjbound : mass P j < (P.prob j - δ) * total P j := by
    apply (div_lt_iff₀ (total_pos P hP j)).mp
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst k
      simp [shift, hij]
      linarith [hP.2.2.2.2.2.1 i]
    · by_cases hkj : k = j
      · subst k
        simpa [shift, Ne.symm hij] using hjpos
      · simpa [shift, hki, hkj] using hP.2.2.2.2.2.1 k
  · rw [sum_shift, hP.2.2.2.2.2.2]
  · intro k hk
    have hki : k ≠ i := by intro heq; subst k; exact hi hk
    have hkj : k ≠ j := by intro heq; subst k; exact hj hk
    simp [shift, hki, hkj]
  · intro k
    by_cases hki : k = i
    · subst k
      simp [shift, hij]
      nlinarith [(self_in_fiber P hP).2.2.2 i, total_pos P hP i]
    · by_cases hkj : k = j
      · subst k
        simpa [shift, Ne.symm hij] using hjbound
      · simpa [shift, hki, hkj] using (self_in_fiber P hP).2.2.2 k

omit [Fintype I] in
theorem transfer_distinct (p : I → ℝ) (i j : I) (hij : i ≠ j)
    (δ ε : ℝ) (hδε : δ ≠ ε) : shift p i j δ ≠ shift p i j ε := by
  intro heq
  have h := congrFun heq i
  simp [shift, hij] at h
  exact hδε (by linarith)

omit [Fintype I] in
theorem transfer_parameters_distinct (P : Parameters I C) (i j : I) (hij : i ≠ j)
    (δ ε : ℝ) (hδε : δ ≠ ε) :
    reparameterize P (shift P.prob i j δ) ≠
      reparameterize P (shift P.prob i j ε) := by
  intro heq
  exact transfer_distinct P.prob i j hij δ ε hδε (congrArg Parameters.prob heq)

theorem two_uncalibrated_ambiguity (P : Parameters I C) (hP : Valid P)
    (i j : I) (hij : i ≠ j) (hi : i ∉ C) (hj : j ∉ C) :
    ∃ Q, Valid Q ∧ SameDistances P Q ∧ P ≠ Q := by
  let δ := (P.prob j - mass P j / total P j) / 2
  have hgap : 0 < P.prob j - mass P j / total P j :=
    sub_pos.mpr (lower_lt_probability P hP j)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδj : δ < P.prob j - mass P j / total P j := by dsimp [δ]; linarith
  let q := shift P.prob i j δ
  have hq : ProbabilityFiber P q := transfer_in_fiber P hP i j hij hi hj δ hδ hδj
  refine ⟨reparameterize P q, (fiber_realization P hP q hq).1,
    (fiber_realization P hP q hq).2, ?_⟩
  intro heq
  have hpi := congrFun (congrArg Parameters.prob heq) i
  change P.prob i = q i at hpi
  simp [q, shift, hij] at hpi
  linarith

/-- Exact sampling criterion, uniform in the number of parents. -/
theorem identifiable_iff_sampling [Nontrivial I] (P : Parameters I C) (hP : Valid P) :
    Identifiable P ↔ (Finset.univ \ C).card ≤ 1 := by
  constructor
  · intro hI
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hic : i ∉ C := (Finset.mem_sdiff.mp hi).2
    have hjc : j ∉ C := (Finset.mem_sdiff.mp hj).2
    obtain ⟨Q, hQ, hD, hne⟩ := two_uncalibrated_ambiguity P hP i j hij hic hjc
    exact hne (hI Q hQ hD)
  · exact identifiable_of_sampling P hP

end MultiParent
