module

public import MRPPhase.Model

@[expose] public section

namespace MRPPhase

open Filter Finset
open scoped BigOperators Topology

theorem refinement_weight {m : ℕ} (Y : Leaves m) (truth : MRPPhase.Tree Y) (S : Splits m) (q : ℝ) :
    splitWeight Y truth S q =
      ∑ U : MRPPhase.Tree Y, if S ⊆ U.val then q^(U.val ∩ truth.val).card else 0 := by
  classical
  have hcount (B : Splits m) : (refCount Y (B ∪ S) : ℝ) =
      ∑ U : MRPPhase.Tree Y, if B ∪ S ⊆ U.val then (1 : ℝ) else 0 := by
    simp [refCount]
  simp only [splitWeight, hcount, Finset.mul_sum, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hs : S ⊆ U.val
  · simp only [hs, union_subset_iff, and_true, ite_true, ← Finset.sum_filter]
    have he : truth.val.powerset.filter (fun B => B ⊆ U.val) =
        (U.val ∩ truth.val).powerset := by
      ext B
      simp [and_comm]
    rw [he]
    have hbinom :
        (∑ B ∈ (U.val ∩ truth.val).powerset, (q-1)^B.card) =
          (∏ _ ∈ U.val ∩ truth.val, ((q-1) + 1)) := by
      simpa only [Finset.prod_const, Finset.prod_const_one, one_pow, mul_one] using
        (Finset.prod_add (fun _ => q-1) (fun _ => 1) (U.val ∩ truth.val)).symm
    simpa using hbinom
  · simp [hs, union_subset_iff]

theorem phase_polynomial_strict_mono : StrictMonoOn phasePolynomial (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have h0 : 0 ≤ x := zero_le_one.trans hx
  have h2 : x^2 < y^2 := pow_lt_pow_left₀ hxy h0 (by norm_num)
  have h3 : x^3 < y^3 := pow_lt_pow_left₀ hxy h0 (by norm_num)
  unfold phasePolynomial
  linarith

theorem unique_critical_root :
    1 < criticalQ ∧ phasePolynomial criticalQ = 0 ∧
      ∀ q : ℝ, 1 < q → phasePolynomial q = 0 → q = criticalQ := by
  have hcont : Continuous phasePolynomial := by unfold phasePolynomial; fun_prop
  have hz : 0 ∈ phasePolynomial '' Set.Icc (1 : ℝ) 2 := by
    apply intermediate_value_Icc (by norm_num) hcont.continuousOn
    norm_num [phasePolynomial]
  obtain ⟨z, hz, hz0⟩ := hz
  have hz1 : 1 < z := by
    rcases hz.1.eq_or_lt with h | h
    · subst z
      norm_num [phasePolynomial] at hz0
    · exact h
  have hunique : ∀ y : ℝ, 1 < y → phasePolynomial y = 0 → y = z := by
    intro y hy hy0
    exact phase_polynomial_strict_mono.injOn hy.le hz1.le (hy0.trans hz0.symm)
  have hset : {q : ℝ | 1 < q ∧ phasePolynomial q = 0} = {z} := by
    ext x
    exact ⟨fun h => hunique x h.1 h.2, fun h => Set.mem_singleton_iff.mp h ▸ ⟨hz1, hz0⟩⟩
  rw [criticalQ, hset, csInf_singleton]
  exact ⟨hz1, hz0, hunique⟩

theorem phase_polynomial_sign (q : ℝ) (hq : 1 ≤ q) :
    (phasePolynomial q < 0 ↔ q < criticalQ) ∧ (0 < phasePolynomial q ↔ criticalQ < q) := by
  obtain ⟨hc, hr, _⟩ := unique_critical_root
  have hmono := phase_polynomial_strict_mono
  exact ⟨by rw [← hr, hmono.lt_iff_lt hq hc.le], by rw [← hr, hmono.lt_iff_lt hc.le hq]⟩

theorem critical_root_bracket :
    (149203 : ℝ) / 100000 < criticalQ ∧ criticalQ < (149204 : ℝ) / 100000 := by
  exact ⟨(phase_polynomial_sign _ (by norm_num)).1.mp (by norm_num [phasePolynomial]),
    (phase_polynomial_sign _ (by norm_num)).2.mp (by norm_num [phasePolynomial])⟩

end MRPPhase
