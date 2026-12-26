import GlassSampling.Defs

namespace GlassSampling
open Polynomial

@[simp] theorem euler_zero : euler 0 = 0 := by simp [euler]
@[simp] theorem euler_X : euler X = X := by simp [euler]
@[simp] theorem euler_add (p q : Poly) : euler (p + q) = euler p + euler q := by
  simp [euler, mul_add]
@[simp] theorem euler_sub (p q : Poly) : euler (p - q) = euler p - euler q := by
  simp [euler, mul_sub]
@[simp] theorem euler_C_mul (a : ℝ) (p : Poly) : euler (C a * p) = C a * euler p := by
  simp [euler, derivative_mul]; ring

theorem euler_mul (p q : Poly) : euler (p * q) = euler p * q + p * euler q := by
  simp [euler, derivative_mul]; ring

@[simp] theorem euler_power (n : ℕ) : euler (X ^ n) = C (n : ℝ) * X ^ n := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, derivative_X_pow_succ, Nat.cast_succ, pow_succ]; ring

@[simp] theorem euler_finset_sum {α : Type*} (U : Finset α) (f : α → Poly) :
    euler (∑ s ∈ U, f s) = ∑ s ∈ U, euler (f s) := by
  simp [euler, Finset.mul_sum]

@[simp] theorem euler_list_sum (ps : List Poly) :
    euler ps.sum = (ps.map euler).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

theorem euler_coeff (p : Poly) (n : ℕ) : (euler p).coeff n = (n : ℝ) * p.coeff n := by
  cases n with
  | zero => simp [euler]
  | succ n => simp [euler, coeff_X_mul, coeff_derivative, mul_comm]

theorem sum_sub_list {α : Type*} (l : List α) (f g : α → Poly) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem sum_weighted_difference {α : Type*} (l : List α) (w : α → ℝ)
    (P Q : α → Poly) (a : ℝ) :
    (l.map (fun x => C (w x) * (C a * P x - Q x))).sum =
      C a * (l.map (fun x => C (w x) * P x)).sum -
        (l.map (fun x => C (w x) * Q x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem bounded_add {p q : Poly} {n : ℕ} (hp : Bounded p n) (hq : Bounded q n) :
    Bounded (p + q) n := by
  intro k hk; simp [hp k hk, hq k hk]

theorem bounded_C_mul (a : ℝ) {p : Poly} {n : ℕ} (hp : Bounded p n) :
    Bounded (C a * p) n := by
  intro k hk; simp [hp k hk]

theorem bounded_list_sum {ps : List Poly} {n : ℕ}
    (h : ∀ p ∈ ps, Bounded p n) : Bounded ps.sum n := by
  induction ps with
  | nil => intro k hk; simp
  | cons p ps ih =>
    exact bounded_add (h p (by simp)) (ih (by intro q hq; exact h q (by simp [hq])))

theorem truncate_eq {q : ℕ} {p : Poly} (h : ∀ n, q ≤ n → p.coeff n = 0) :
    truncate q p = p := by
  ext n
  by_cases hn : n < q
  · simp [truncate, coeff_C_mul_X_pow, hn]
  · simp [truncate, coeff_C_mul_X_pow, hn, h n (by omega)]

theorem lowerFlow_bounded (q : ℕ) (p : Poly) : Bounded (lowerFlow q p) q := by
  intro k hk
  simp only [lowerFlow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  have hnq : n < q := Finset.mem_range.mp hn
  simp [coeff_C_mul, coeff_X_pow, ne_of_gt hk, show k ≠ n by omega]

@[simp] theorem lowerFlow_one (q : ℕ) (p : Poly) : (lowerFlow q p).eval 1 = 0 := by
  simp [lowerFlow, eval_finsetSum]

theorem lowerFlow_zero (q : ℕ) (p : Poly) (hq : 0 < q) (hp : p.coeff 0 = 0) :
    (lowerFlow q p).coeff 0 = 0 := by
  simp only [lowerFlow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hn0 : n = 0
  · subst n; simp [hp]
  · simp [coeff_C_mul, coeff_X_pow, Ne.symm hn0, ne_of_lt hq]

theorem lowerFlow_euler (q : ℕ) (p : Poly) :
    euler (lowerFlow q p) = C (q : ℝ) * lowerFlow q p - truncate q p := by
  simp only [lowerFlow, truncate, euler_finset_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hnq : (n : ℝ) < q := by exact_mod_cast Finset.mem_range.mp hn
  have hne : (q : ℝ) - n ≠ 0 := by linarith
  have hc : (p.coeff n / ((q : ℝ) - n)) * (q - n) = p.coeff n := by
    exact div_mul_cancel₀ _ hne
  simp only [euler_C_mul, euler_sub, euler_power]
  have hc' : C (p.coeff n / ((q : ℝ) - n)) * (C (q : ℝ) - C (n : ℝ)) =
      (C (p.coeff n) : Poly) := by rw [← map_sub, ← map_mul, hc]
  linear_combination - (X ^ n) * hc'

theorem lowerFlow_equation {q : ℕ} {p : Poly}
    (h : ∀ n, q ≤ n → p.coeff n = 0) :
    euler (lowerFlow q p) = C (q : ℝ) * lowerFlow q p - p := by
  rw [lowerFlow_euler, truncate_eq h]

/-- The all-state construction produces a valid finite backward certificate. -/
theorem build_spec {α : Type*} (D : Triangular α) (seed : α → ℝ) (s : α) :
    Bounded (build D seed s) (D.exponent s) ∧
    (build D seed s).coeff 0 = 0 ∧
    (build D seed s).eval 1 = seed s ∧
    euler (build D seed s) = C (D.exponent s : ℝ) * build D seed s -
      ((D.edges s).attach.map (fun e => C e.val.1 * build D seed e.val.2)).sum := by
  generalize hn : D.exponent s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have hchild : ∀ e : { e // e ∈ D.edges s },
        Bounded (build D seed e.val.2) (D.exponent e.val.2) ∧
        (build D seed e.val.2).coeff 0 = 0 := by
      intro e
      have hi := ih (D.exponent e.val.2) (by simpa [← hn] using D.lower s e.val e.property)
        e.val.2 rfl
      exact ⟨hi.1, hi.2.1⟩
    have hlow : ∀ e : { e // e ∈ D.edges s },
        euler (lowerFlow (D.exponent s) (build D seed e.val.2)) =
          C (D.exponent s : ℝ) * lowerFlow (D.exponent s) (build D seed e.val.2) -
            build D seed e.val.2 := by
      intro e
      apply lowerFlow_equation
      intro k hk
      exact (hchild e).1 k (lt_of_lt_of_le (D.lower s e.val e.property) hk)
    rw [← hn]
    have hdef := build.eq_def D seed s
    simp only [hdef]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply bounded_add
      · intro k hk; simp [coeff_C_mul_X_pow, ne_of_gt hk]
      · apply bounded_list_sum
        intro p hp
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
        exact bounded_C_mul _ (lowerFlow_bounded _ _)
    · simp only [coeff_add, coeff_C_mul_X_pow, ne_of_lt (D.positive s), if_false,
        zero_add, coeff_list_sum_map]
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      simp [lowerFlow_zero _ _ (D.positive s) (hchild e).2]
    · simp [eval_listSum, List.map_map, Function.comp_def]
    · simp only [euler_add, euler_C_mul, euler_power, euler_list_sum, List.map_map,
        Function.comp_def]
      simp_rw [hlow]
      rw [sum_weighted_difference]
      ring

theorem build_backward {α : Type*} (D : Triangular α) (seed : α → ℝ) :
    Backward D seed (build D seed) := by
  intro s
  exact ⟨(build_spec D seed s).2.2.1, (build_spec D seed s).2.2.2⟩

/-- A polynomial with a single Euler eigenvalue is determined by its value at 1. -/
theorem euler_eigen_unique (q : ℕ) (p : Poly)
    (he : euler p = C (q : ℝ) * p) (h1 : p.eval 1 = 0) : p = 0 := by
  have hmono : p = C (p.coeff q) * X ^ q := by
    ext n
    by_cases hn : n = q
    · subst n; simp
    · have hc := congrArg (fun r : Poly => r.coeff n) he
      simp only [euler_coeff, coeff_C_mul] at hc
      have hne : (n : ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
      have hz : p.coeff n = 0 := (mul_eq_zero.mp (by nlinarith :
        ((n : ℝ) - q) * p.coeff n = 0)).resolve_left hne
      simp [coeff_C_mul_X_pow, hn, hz]
  rw [hmono] at h1
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h1
  rw [hmono, h1]
  simp

theorem backward_unique {α : Type*} (D : Triangular α) (seed : α → ℝ)
    (P Q : α → Poly) (hP : Backward D seed P) (hQ : Backward D seed Q) : P = Q := by
  funext s
  generalize hn : D.exponent s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have hc : ∀ e : { e // e ∈ D.edges s }, P e.val.2 = Q e.val.2 := by
      intro e
      exact ih _ (by simpa [← hn] using D.lower s e.val e.property) e.val.2 rfl
    apply sub_eq_zero.mp
    apply euler_eigen_unique (D.exponent s)
    · rw [euler_sub, (hP s).2, (hQ s).2]
      simp_rw [hc]
      ring
    · simp [(hP s).1, (hQ s).1]

end GlassSampling
