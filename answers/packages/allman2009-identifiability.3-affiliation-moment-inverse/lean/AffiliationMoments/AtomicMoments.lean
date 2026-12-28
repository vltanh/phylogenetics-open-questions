import AffiliationMoments.AtomicDefs

/-!
Finite atomic uniqueness by a squared vanishing polynomial.  The competing
number of atoms is unrestricted.  These proofs are source-reviewed drafts;
Lean elaboration and kernel checking have not been run.
-/
noncomputable section

namespace AffiliationMoments.Atomic

open scoped BigOperators
open Polynomial

local instance : DecidableEq ℝ := Classical.decEq ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem expectation_coeff (w x : ι → ℝ) (P : Polynomial ℝ) :
    expectation w x P =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * moment w x k := by
  classical
  simp only [expectation, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem polynomial_expectation_eq (w x : ι → ℝ) (v y : κ → ℝ)
    (N : ℕ) (h : ∀ k, k ≤ N → moment w x k = moment v y k)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ N) :
    expectation w x P = expectation v y P := by
  rw [expectation_coeff, expectation_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hP)]

theorem vanishing_eval (s : Finset ℝ) (a : ℝ) :
    (vanishing s).eval a = ∏ b ∈ s, (a - b) := by
  simp [vanishing, Polynomial.eval_prod]

theorem vanishing_eval_zero_iff (s : Finset ℝ) (a : ℝ) :
    (vanishing s).eval a = 0 ↔ a ∈ s := by
  classical
  rw [vanishing_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨b, hb, hab⟩
    have hab' : a = b := sub_eq_zero.mp hab
    simpa [hab'] using hb
  · intro ha
    exact ⟨a, ha, sub_self a⟩

theorem vanishing_degree (s : Finset ℝ) :
    (vanishing s).natDegree ≤ s.card := by
  classical
  simpa [vanishing] using
    (Polynomial.natDegree_prod_le s (fun a : ℝ => Polynomial.X - Polynomial.C a))

theorem vanishing_square_degree (s : Finset ℝ) :
    ((vanishing s) ^ 2).natDegree ≤ 2 * s.card :=
  Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (vanishing_degree s))

/-- The square annihilator excludes every competing atom outside the source support. -/
theorem support_recovered (w x : ι → ℝ) (v y : κ → ℝ) (s : Finset ℝ)
    (hx : ∀ i, x i ∈ s) (hv : ∀ j, 0 < v j)
    (h : ∀ k, k ≤ 2 * s.card → moment w x k = moment v y k) :
    ∀ j, y j ∈ s := by
  classical
  have hzero : expectation w x ((vanishing s) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Polynomial.eval_pow]
    rw [(vanishing_eval_zero_iff s (x i)).2 (hx i)]
    ring
  have hvzero : expectation v y ((vanishing s) ^ 2) = 0 := by
    rw [← polynomial_expectation_eq w x v y (2 * s.card) h _
      (vanishing_square_degree s)]
    exact hzero
  intro j
  have hnonneg : ∀ k : κ, 0 ≤ v k * ((vanishing s).eval (y k)) ^ 2 := by
    intro k
    exact mul_nonneg (le_of_lt (hv k)) (sq_nonneg _)
  have hsum : (∑ k, v k * ((vanishing s).eval (y k)) ^ 2) = 0 := by
    simpa [expectation] using hvzero
  have hle : v j * ((vanishing s).eval (y j)) ^ 2 ≤ 0 := by
    calc
      v j * ((vanishing s).eval (y j)) ^ 2 ≤
          ∑ k, v k * ((vanishing s).eval (y k)) ^ 2 :=
        Finset.single_le_sum (fun k hk => hnonneg k) (Finset.mem_univ j)
      _ = 0 := hsum
  have hz : v j * ((vanishing s).eval (y j)) ^ 2 = 0 :=
    le_antisymm hle (hnonneg j)
  have hsquare : ((vanishing s).eval (y j)) ^ 2 = 0 :=
    (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hv j))
  have hroot : (vanishing s).eval (y j) = 0 := by nlinarith [sq_nonneg ((vanishing s).eval (y j))]
  exact (vanishing_eval_zero_iff s (y j)).1 hroot

theorem selector_expectation (w x : ι → ℝ) (s : Finset ℝ) (a : ℝ)
    (hx : ∀ i, x i ∈ s) :
    expectation w x (vanishing (s.erase a)) =
      (vanishing (s.erase a)).eval a * massAt w x a := by
  classical
  simp only [expectation, massAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hia : x i = a
  · simp [hia, mul_comm]
  · have hi' : x i ∈ s.erase a := Finset.mem_erase.mpr ⟨hia, hx i⟩
    rw [(vanishing_eval_zero_iff _ _).2 hi']
    simp [hia]

/-- Both support and all atom masses are determined by the first 2r moments. -/
theorem mass_recovered (w x : ι → ℝ) (v y : κ → ℝ) (s : Finset ℝ)
    (hx : ∀ i, x i ∈ s) (hv : ∀ j, 0 < v j)
    (h : ∀ k, k ≤ 2 * s.card → moment w x k = moment v y k) :
    ∀ a, massAt w x a = massAt v y a := by
  classical
  have hy := support_recovered w x v y s hx hv h
  intro a
  by_cases ha : a ∈ s
  · have hdeg : (vanishing (s.erase a)).natDegree ≤ 2 * s.card := by
      have hcard : (s.erase a).card ≤ s.card := Finset.card_le_card (Finset.erase_subset _ _)
      exact (vanishing_degree _).trans (by omega)
    have he := polynomial_expectation_eq w x v y (2 * s.card) h
      (vanishing (s.erase a)) hdeg
    rw [selector_expectation w x s a hx, selector_expectation v y s a hy] at he
    have hne : (vanishing (s.erase a)).eval a ≠ 0 := by
      rw [ne_eq, vanishing_eval_zero_iff]
      exact Finset.notMem_erase a s
    exact mul_left_cancel₀ hne he
  · have hxne : ∀ i, x i ≠ a := by
      intro i hia
      exact ha (hia ▸ hx i)
    have hyne : ∀ j, y j ≠ a := by
      intro j hja
      exact ha (hja ▸ hy j)
    simp [massAt, hxne, hyne]

theorem probability_mass (p : ι → ℝ) (a : ℝ) :
    massAt p p a = a * multiplicity p a := by
  classical
  simp only [massAt, multiplicity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hia : p i = a <;> simp [hia]

/-- The full multiset of positive class proportions, with arbitrary competing size. -/
theorem proportions_recovered (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (h : ∀ k, k ≤ 2 * (atomSet p).card → moment p p k = moment q q k) :
    ∀ a, multiplicity p a = multiplicity q a := by
  classical
  have hx : ∀ i, p i ∈ atomSet p := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hm := mass_recovered p p q q (atomSet p) hx hq h
  intro a
  by_cases ha : a = 0
  · subst a
    have hpn : ∀ i, p i ≠ 0 := fun i => ne_of_gt (hp i)
    have hqn : ∀ j, q j ≠ 0 := fun j => ne_of_gt (hq j)
    simp [multiplicity, hpn, hqn]
  · have hh := hm a
    rw [probability_mass, probability_mass] at hh
    exact mul_left_cancel₀ ha hh

end AffiliationMoments.Atomic
