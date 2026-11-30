module

public import GeneralRF.Defs

@[expose] public section

namespace GeneralRF

open scoped BigOperators
open Finset Polynomial

def closeAddHom (q : ℕ → Poly) : Table →+ Poly where
  toFun := closeTable q
  map_zero' := by simp [closeTable]
  map_add' P Q := by
    apply Polynomial.sum_add_index
    · intro w
      simp
    · intro w a b
      exact add_mul a b (q w)

@[simp] theorem close_zero (q : ℕ → Poly) : closeTable q 0 = 0 := by
  simp [closeTable]

@[simp] theorem close_add (q : ℕ → Poly) (P Q : Table) :
    closeTable q (P + Q) = closeTable q P + closeTable q Q :=
  (closeAddHom q).map_add P Q

@[simp] theorem close_monomial (q : ℕ → Poly) (w : ℕ) (a : Poly) :
    closeTable q (monomial w a) = a * q w := by
  simp [closeTable]

theorem close_sum {ι : Type*} (q : ℕ → Poly) (s : Finset ι) (P : ι → Table) :
    closeTable q (∑ i ∈ s, P i) = ∑ i ∈ s, closeTable q (P i) :=
  map_sum (closeAddHom q) P s

@[simp] theorem join_zero_left (q : ℕ → Poly) (P : Table) : joinTables q 0 P = 0 := by
  simp [joinTables]

@[simp] theorem join_zero_right (q : ℕ → Poly) (P : Table) : joinTables q P 0 = 0 := by
  simp [joinTables]

theorem join_add_left (q : ℕ → Poly) (P Q R : Table) :
    joinTables q (P + Q) R = joinTables q P R + joinTables q Q R := by
  simp only [joinTables]
  ring

theorem join_add_right (q : ℕ → Poly) (P Q R : Table) :
    joinTables q P (Q + R) = joinTables q P Q + joinTables q P R := by
  simp only [joinTables, close_add, mul_add, map_add]
  ring

theorem join_sum_left {ι : Type*} (q : ℕ → Poly) (s : Finset ι)
    (P : ι → Table) (Q : Table) :
    joinTables q (∑ i ∈ s, P i) Q = ∑ i ∈ s, joinTables q (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, join_add_left, ih]

theorem join_sum_right {ι : Type*} (q : ℕ → Poly) (s : Finset ι)
    (P : Table) (Q : ι → Table) :
    joinTables q P (∑ i ∈ s, Q i) = ∑ i ∈ s, joinTables q P (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, join_add_right, ih]

theorem join_monomials (q : ℕ → Poly) (a b : ℕ) (P Q : Poly) :
    joinTables q (monomial a P) (monomial b Q) =
      monomial (a + b) ((X : Poly) * P * Q) +
        monomial a ((1 - (X : Poly) ^ 2) * P * Q * q b) := by
  simp only [joinTables, close_monomial, monomial_mul_monomial, C_mul_monomial]
  congr 1 <;> congr 1 <;> ring

theorem cutTable_vertex (q : ℕ → Poly) (w : ℕ) :
    cutTable q (.vertex w) = monomial w 1 := by
  simp [cutTable, Choices, openWeight, cutTerm]

theorem cutTable_join (q : ℕ → Poly) (A B : Core) :
    cutTable q (.join A B) = joinTables q (cutTable q A) (cutTable q B) := by
  classical
  conv_rhs =>
    rw [cutTable, cutTable, join_sum_left]
    simp_rw [join_sum_right, join_monomials]
  simp [cutTable, Choices, Fintype.sum_prod_type, Fintype.sum_bool,
    openWeight, cutTerm, Finset.sum_add_distrib, add_comm]

/-- Grouping by open-component weight preserves the entire independent cut sum. -/
theorem dynamic_eq_cutTable (q : ℕ → Poly) (T : Core) :
    dynamicTable q T = cutTable q T := by
  induction T with
  | vertex w => exact (cutTable_vertex q w).symm
  | join A B hA hB =>
    rw [dynamicTable, hA, hB, cutTable_join]

/-- Complete DP correctness for the classical contraction/cut polynomial.
No relationship between local q-values is required. -/
theorem dynamic_eq_cutPolynomial (q : ℕ → Poly) (T : Core) :
    dynamicPolynomial q T = cutPolynomial q T := by
  classical
  simp only [dynamicPolynomial, dynamic_eq_cutTable, cutTable, close_sum,
    close_monomial, cutPolynomial]

theorem openWeight_le_mass (T : Core) (c : Choices T) :
    openWeight T c ≤ T.mass := by
  induction T with
  | vertex w => simp [openWeight, Core.mass]
  | join A B hA hB =>
    rcases c with ⟨cut, a, b⟩
    cases cut with
    | false => simpa [openWeight, Core.mass] using Nat.add_le_add (hA a) (hB b)
    | true =>
      simpa [openWeight, Core.mass] using (hA a).trans (Nat.le_add_right A.mass B.mass)

theorem openWeight_pos (T : Core) (hT : T.Positive) (c : Choices T) :
    0 < openWeight T c := by
  induction T with
  | vertex w => exact hT
  | join A B hA hB =>
    rcases c with ⟨cut, a, b⟩
    cases cut with
    | false => simpa [openWeight] using Nat.add_pos_left (hA hT.1 a) (openWeight B b)
    | true => simpa [openWeight] using hA hT.1 a

/-- The DP has at most mass+1 state indices, independently of its 2^edges specification. -/
theorem dynamic_degree_le_mass (q : ℕ → Poly) (T : Core) :
    (dynamicTable q T).natDegree ≤ T.mass := by
  classical
  rw [dynamic_eq_cutTable, cutTable]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c _
  exact (natDegree_monomial_le _).trans (openWeight_le_mass T c)

theorem dynamic_support_card_le (q : ℕ → Poly) (T : Core) :
    (dynamicTable q T).support.card ≤ T.mass + 1 := by
  classical
  have hs : (dynamicTable q T).support ⊆ range (T.mass + 1) := by
    intro w hw
    apply mem_range.mpr
    have h₁ := le_natDegree_of_ne_zero (mem_support_iff.mp hw)
    have h₂ := dynamic_degree_le_mass q T
    omega
  simpa using Finset.card_le_card hs

theorem choices_card (T : Core) : Fintype.card (Choices T) = 2 ^ T.edges := by
  induction T with
  | vertex w => simp [Choices, Core.edges]
  | join A B hA hB =>
    simp only [Choices, Fintype.card_prod, Fintype.card_bool, hA, hB, Core.edges,
      pow_add, pow_one]
    ring

theorem star_degree (w : ℕ) : (starPolynomial w).natDegree ≤ w - 1 := by
  classical
  unfold starPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hj' : j < w := mem_range.mp hj
  exact (natDegree_monomial_le _).trans (by omega)

theorem star_one : starPolynomial 1 = 1 := by
  simp [starPolynomial, starCount]

theorem cutTerm_degree (q : ℕ → Poly)
    (hq : ∀ w, 0 < w → (q w).natDegree ≤ w - 1)
    (T : Core) (hT : T.Positive) (c : Choices T) :
    (cutTerm q T c).natDegree ≤ T.mass + T.edges - openWeight T c := by
  induction T with
  | vertex w => simp [cutTerm]
  | join A B hA hB =>
    rcases c with ⟨cut, a, b⟩
    have ha := hA hT.1 a
    have hb := hB hT.2 b
    have hwa := openWeight_le_mass A a
    have hwb := openWeight_le_mass B b
    have hpb := openWeight_pos B hT.2 b
    have hqb := hq (openWeight B b) hpb
    cases cut with
    | false =>
      simp only [cutTerm, openWeight, Bool.false_eq_true, ↓reduceIte]
      calc
        ((X : Poly) * cutTerm q A a * cutTerm q B b).natDegree ≤
            1 + (cutTerm q A a).natDegree + (cutTerm q B b).natDegree := by
          have h₁ := natDegree_mul_le ((X : Poly) * cutTerm q A a) (cutTerm q B b)
          have h₂ := natDegree_mul_le (X : Poly) (cutTerm q A a)
          simp only [natDegree_X] at h₂
          omega
        _ ≤ A.mass + B.mass + (A.edges + B.edges + 1) -
            (openWeight A a + openWeight B b) := by omega
    | true =>
      simp only [cutTerm, openWeight, ↓reduceIte]
      have hz : (1 - (X : Poly) ^ 2).natDegree ≤ 2 := by
        exact (natDegree_sub_le _ _).trans (by simp)
      calc
        ((1 - (X : Poly) ^ 2) * cutTerm q A a * cutTerm q B b *
            q (openWeight B b)).natDegree ≤
            2 + (cutTerm q A a).natDegree + (cutTerm q B b).natDegree +
              (q (openWeight B b)).natDegree := by
          have h₁ := natDegree_mul_le
            ((1 - (X : Poly) ^ 2) * cutTerm q A a * cutTerm q B b) (q (openWeight B b))
          have h₂ := natDegree_mul_le
            ((1 - (X : Poly) ^ 2) * cutTerm q A a) (cutTerm q B b)
          have h₃ := natDegree_mul_le (1 - (X : Poly) ^ 2) (cutTerm q A a)
          omega
        _ ≤ A.mass + B.mass + (A.edges + B.edges + 1) - openWeight A a := by omega

/-- Each stored polynomial has linearly many coefficient positions. -/
theorem dynamic_coefficient_degree (q : ℕ → Poly)
    (hq : ∀ w, 0 < w → (q w).natDegree ≤ w - 1)
    (T : Core) (hT : T.Positive) (w : ℕ) :
    ((dynamicTable q T).coeff w).natDegree ≤ T.mass + T.edges := by
  classical
  rw [dynamic_eq_cutTable, cutTable, finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c _
  by_cases hc : openWeight T c = w
  · simp only [coeff_monomial_apply, hc, if_true]
    exact (cutTerm_degree q hq T hT c).trans (Nat.sub_le _ _)
  · simp [coeff_monomial_apply, hc]

theorem dynamic_polynomial_degree (q : ℕ → Poly)
    (hq : ∀ w, 0 < w → (q w).natDegree ≤ w - 1)
    (T : Core) (hT : T.Positive) :
    (dynamicPolynomial q T).natDegree ≤ T.mass + T.edges - 1 := by
  classical
  rw [dynamic_eq_cutPolynomial, cutPolynomial]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c _
  have h₁ := natDegree_mul_le (cutTerm q T c) (q (openWeight T c))
  have h₂ := cutTerm_degree q hq T hT c
  have hp := openWeight_pos T hT c
  have hw := openWeight_le_mass T c
  have h₃ := hq (openWeight T c) hp
  omega

theorem full_dynamic_eq_cut (n : ℕ) (T : Core) :
    fullDynamicPolynomial n T = (1 + X) ^ n * cutPolynomial starPolynomial T := by
  rw [fullDynamicPolynomial, dynamic_eq_cutPolynomial]

end GeneralRF
