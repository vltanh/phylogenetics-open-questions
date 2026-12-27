module

public import NetworkFit.Finite

@[expose] public section

namespace NetworkFit

open scoped BigOperators

theorem iid_nonneg {A : Type} (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∀ n (x : Word A n), 0 ≤ iid p n x := by
  intro n
  induction n with
  | zero => intro x; exact zero_le_one
  | succ n ih => intro x; exact mul_nonneg (hp x.1) (ih x.2)

theorem iid_positive {A : Type} (p : A → ℝ) (hp : ∀ x, 0 < p x) :
    ∀ n (x : Word A n), 0 < iid p n x := by
  intro n
  induction n with
  | zero => intro x; exact zero_lt_one
  | succ n ih => intro x; exact mul_pos (hp x.1) (ih x.2)

theorem iid_normalized {A : Type} [Fintype A] (p : A → ℝ)
    (hp : ∑ x, p x = 1) : ∀ n, ∑ x : Word A n, iid p n x = 1 := by
  intro n
  induction n with
  | zero => change (∑ _x : Unit, (1 : ℝ)) = 1; rw [Fintype.sum_unique]
  | succ n ih =>
      change (∑ x : A × Word A n, p x.1 * iid p n x.2) = 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ih, mul_one]
      exact hp

/-- Independence is only across whole loci; a projection of an iid locus word is iid. -/
theorem iid_projection {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (μ : Law A) (g : A → B) :
    ∀ n (y : Word B n),
      (∑ x : Word A n, if mapWord g n x = y then iid μ.mass n x else 0) =
        iid (marginal μ g) n y := by
  classical
  intro n
  induction n with
  | zero =>
      intro y
      cases y
      change (∑ x : Unit, if () = () then (1 : ℝ) else 0) = 1
      rw [Fintype.sum_unique, ite_eq_left rfl]
  | succ n ih =>
      rintro ⟨y, ys⟩
      change (∑ x : A × Word A n,
        if (g x.1, mapWord g n x.2) = (y, ys) then μ.mass x.1 * iid μ.mass n x.2
        else 0) = marginal μ g y * iid (marginal μ g) n ys
      rw [Fintype.sum_prod_type]
      calc
        (∑ a, ∑ w : Word A n,
          if (g a, mapWord g n w) = (y, ys) then μ.mass a * iid μ.mass n w else 0)
          = ∑ a, (if g a = y then μ.mass a else 0) *
              ∑ w : Word A n, if mapWord g n w = ys then iid μ.mass n w else 0 := by
                apply Finset.sum_congr rfl
                intro a _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro w _
                by_cases ha : g a = y <;> by_cases hw : mapWord g n w = ys <;>
                  simp [ha, hw]
        _ = marginal μ g y * iid (marginal μ g) n ys := by
          rw [ih]
          rw [← Finset.sum_mul]
          rfl

theorem predictive_positive (c : Counts) (j : Fin 3) : 0 < predictive c j := by
  unfold predictive countTotal
  split_ifs <;> positivity

theorem predictive_normalized (c : Counts) : ∑ j : Fin 3, predictive c j = 1 := by
  rcases c with ⟨a, b, c⟩
  simp [Fin.sum_univ_succ, predictive, countTotal]
  have hd : (a : ℝ) + b + c + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem polya_positive (c : Counts) : ∀ n (x : Word (Fin 3) n), 0 < polya c n x := by
  intro n
  induction n generalizing c with
  | zero => intro x; exact zero_lt_one
  | succ n ih => intro x; exact mul_pos (predictive_positive c x.1) (ih _ x.2)

theorem polya_normalized (c : Counts) : ∀ n, ∑ x : Word (Fin 3) n, polya c n x = 1 := by
  intro n
  induction n generalizing c with
  | zero => change (∑ _x : Unit, (1 : ℝ)) = 1; rw [Fintype.sum_unique]
  | succ n ih =>
      change (∑ x : Fin 3 × Word (Fin 3) n,
        predictive c x.1 * polya (increment c x.1) n x.2) = 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ih, mul_one]
      exact predictive_normalized c

theorem dirichletMass_positive (c : Counts) : 0 < dirichletMass c := by
  unfold dirichletMass
  positivity

theorem dirichletMass_zero : dirichletMass (0, 0, 0) = 1 := by
  norm_num [dirichletMass, countTotal]

theorem dirichletMass_step (c : Counts) (j : Fin 3) :
    dirichletMass (increment c j) = dirichletMass c * predictive c j := by
  rcases c with ⟨a, b, c⟩
  fin_cases j <;> simp only [increment, dirichletMass, predictive, countTotal]
  all_goals simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, show (1:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, ↓reduceIte]
  all_goals
    have h0 : ((a + b + c + 2).factorial : ℝ) ≠ 0 := by positivity
    have h1 : (a : ℝ) + b + c + 3 ≠ 0 := by positivity
  · rw [show a + 1 + b + c + 2 = (a + b + c + 2) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [show a + (b + 1) + c + 2 = (a + b + c + 2) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [show a + b + (c + 1) + 2 = (a + b + c + 2) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem polya_closed (c : Counts) : ∀ n (x : Word (Fin 3) n),
    polya c n x = dirichletMass (finalCounts c n x) / dirichletMass c := by
  intro n
  induction n generalizing c with
  | zero =>
      intro x
      simp [polya, finalCounts, (dirichletMass_positive c).ne']
  | succ n ih =>
      intro x
      simp only [polya, finalCounts]
      rw [ih, dirichletMass_step]
      have hd := (dirichletMass_positive c).ne'
      have hp := (predictive_positive c x.1).ne'
      field_simp [hd, hp]

theorem universal_mass (n : ℕ) (x : Word (Fin 3) n) :
    polya (0,0,0) n x = dirichletMass (finalCounts (0,0,0) n x) := by
  rw [polya_closed, dirichletMass_zero, div_one]

theorem quartetLikelihood_increment (c : Counts) (p : Fin 3 → ℝ) (j : Fin 3) :
    quartetLikelihood (increment c j) p = quartetLikelihood c p * p j := by
  rcases c with ⟨a,b,c⟩
  fin_cases j <;> simp [increment, quartetLikelihood, pow_succ] <;> ring

theorem final_likelihood (c : Counts) (p : Fin 3 → ℝ) :
    ∀ n (x : Word (Fin 3) n),
      quartetLikelihood (finalCounts c n x) p = quartetLikelihood c p * iid p n x := by
  intro n
  induction n generalizing c with
  | zero => intro x; simp [finalCounts, iid]
  | succ n ih =>
      intro x
      simp only [finalCounts, iid]
      rw [ih, quartetLikelihood_increment]
      ring

theorem iid_count_likelihood (p : Fin 3 → ℝ) (n : ℕ) (x : Word (Fin 3) n) :
    iid p n x = quartetLikelihood (finalCounts (0,0,0) n x) p := by
  rw [final_likelihood]
  simp [quartetLikelihood]

end NetworkFit
