import DiscreteBootstrap.Defs

noncomputable section
open scoped BigOperators
open Polynomial
namespace DiscreteBootstrap

theorem cap_coeff (j : ℕ) (q : ℝ) (s : ℕ) :
    (cap j q).coeff s = if s ≤ j then
      Polynomial.monomial (if s = j then 1 else 0) (q ^ s / (s.factorial : ℝ)) else 0 := by
  classical
  simp only [cap, Polynomial.finsetSum_coeff, atom, Polynomial.coeff_monomial_apply]
  by_cases hs : s ≤ j
  · rw [if_pos hs]
    let a : Fin (j + 1) := ⟨s, by omega⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro b _ hb
      have hbs : b.val ≠ s := by
        intro h
        apply hb
        exact Fin.ext h
      simp [hbs]
    · simp
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro a _
    have ha : a.val ≠ s := by omega
    simp [ha]

theorem coeff2_cap (j : ℕ) (q : ℝ) (s h : ℕ) :
    coeff2 (cap j q) s h = atomTable j q s h := by
  rw [coeff2, cap_coeff]
  by_cases hs : s ≤ j
  · rw [if_pos hs, Polynomial.coeff_monomial_apply]
    simp [atomTable, hs, eq_comm]
  · simp [hs, atomTable]

theorem coeff2_mul (P Q : Poly2) (s h : ℕ) :
    coeff2 (P * Q) s h = convolution (coeff2 P) (coeff2 Q) s h := by
  simp only [coeff2, convolution, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]

/-- The coefficient dynamic program equals the product of the rival factors. -/
theorem dynamic_eq_coeff2 (j : ℕ) (q : List ℝ) (s h : ℕ) :
    dynamic j q s h = coeff2 (rivals j q) s h := by
  induction q generalizing s h with
  | nil =>
      by_cases hs : s = 0 <;> simp [hs, dynamic, rivals, coeff2, Polynomial.coeff_one, eq_comm, and_comm,
        ite_and]
  | cons x xs ih =>
      simp only [dynamic, rivals, List.map_cons, List.prod_cons]
      rw [coeff2_mul]
      simp only [convolution]
      simp_rw [ih, coeff2_cap]
      rfl

private theorem prod_monomial2 {ι : Type*} (s : Finset ι)
    (a b : ι → ℕ) (c : ι → ℝ) :
    (∏ i ∈ s, Polynomial.monomial (a i) (Polynomial.monomial (b i) (c i))) =
      Polynomial.monomial (∑ i ∈ s, a i)
        (Polynomial.monomial (∑ i ∈ s, b i) (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        Polynomial.monomial_mul_monomial]

theorem rivals_expansion (j : ℕ) (q : List ℝ) :
    rivals j q = ∑ a : Fin q.length → Fin (j + 1),
      Polynomial.monomial (∑ i, (a i).val)
        (Polynomial.monomial (∑ i, if (a i).val = j then 1 else 0)
          (∏ i, q.get i ^ (a i).val / ((a i).val.factorial : ℝ))) := by
  classical
  have hp : rivals j q = ∏ i : Fin q.length, cap j (q.get i) := by
    symm
    simpa only [rivals, List.get_eq_getElem] using
      (Fin.prod_univ_fun_getElem q (cap j))
  rw [hp]
  simp only [cap, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact prod_monomial2 Finset.univ
    (fun i => (a i).val) (fun i => if (a i).val = j then 1 else 0)
    (fun i => q.get i ^ (a i).val / ((a i).val.factorial : ℝ))

/-- Exact coefficients equal the independent multinomial count-vector enumeration. -/
theorem coeff2_rivals_eq_enumeration (j : ℕ) (q : List ℝ) (s h : ℕ) :
    coeff2 (rivals j q) s h = enumeration j q s h := by
  classical
  rw [coeff2, rivals_expansion]
  simp only [Polynomial.finsetSum_coeff, enumeration]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : (∑ i, (a i).val) = s <;>
    by_cases hh : (∑ i, if (a i).val = j then 1 else 0) = h <;>
    simp only [Polynomial.coeff_monomial_apply, hs, hh, if_true, if_false, and_self, false_and, true_and, Polynomial.coeff_zero]

/-- The algorithm computes the explicit finite multinomial law, at every sample size. -/
theorem algorithm_exact (m : ℕ) (p : ℝ) (q : List ℝ) :
    algorithm m p q = response m p q := by
  unfold algorithm response
  simp_rw [dynamic_eq_coeff2, coeff2_rivals_eq_enumeration]

theorem response_coefficients (m : ℕ) (p : ℝ) (q : List ℝ) :
    response m p q = (m.factorial : ℝ) * ∑ k ∈ Finset.range m,
      p ^ (k + 1) / ((k + 1).factorial : ℝ) *
        ∑ h ∈ Finset.range (m - (k + 1) + 1),
          coeff2 (rivals (k + 1) q) (m - (k + 1)) h / (h + 1 : ℝ) := by
  simp only [response, coeff2_rivals_eq_enumeration]

end DiscreteBootstrap
