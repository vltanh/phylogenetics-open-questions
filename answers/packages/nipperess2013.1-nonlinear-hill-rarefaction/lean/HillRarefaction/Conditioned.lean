module

public import HillRarefaction.Packed
public import HillRarefaction.ConditionedDefs

@[expose] public section

namespace HillRarefaction

open scoped BigOperators

/-- A path-length score cannot exceed the sum of all lengths times sample size. -/
theorem mass_le_total_length (t : Tree ℕ) :
    ∀ s : Finset (Obs t), mass t s ≤ totalLength t * s.card := by
  induction t with
  | leaf n l => intro s; exact le_rfl
  | node l a b ia ib =>
      intro s
      have ha := (ia s.toLeft).trans
        (Nat.mul_le_mul_left (totalLength a) (Finset.card_toLeft_le (u := s)))
      have hb := (ib s.toRight).trans
        (Nat.mul_le_mul_left (totalLength b) (Finset.card_toRight_le (u := s)))
      simp only [mass, totalLength]
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (le_refl _) ha) hb

/-- Multiplying marked edge weights records mass and the ordinary potential product. -/
theorem weight_mass_monomial (f : ℕ → ℕ → ℝ) (t : Tree ℕ)
    (s : Finset (Obs t)) :
    weight (fun l k => Polynomial.monomial (l * k) (f l k)) t s =
      Polynomial.monomial (mass t s) (weight f t s) := by
  induction t with
  | leaf n l => rfl
  | node l a b ia ib =>
      simp only [weight, mass]
      rw [ia, ib]
      simp only [Polynomial.monomial_mul_monomial]

/-- Each coefficient is a weighted sum over actual subsets of that path length. -/
theorem mass_marked_coefficient (f : ℕ → ℕ → ℝ) (t : Tree ℕ) (m a : ℕ) :
    (massMarkedTable f t m).coeff a =
      ∑ s : Finset (Obs t), if s.card = m ∧ mass t s = a then weight f t s else 0 := by
  classical
  rw [massMarkedTable, table_correct]
  unfold subsetSum
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp_all [weight_mass_monomial, Polynomial.coeff_monomial, eq_comm]

/-- Conditioning permits edge potentials depending on the sample's own total depth. -/
theorem conditioned_weight_exact (f : ℕ → ℕ → ℕ → ℝ) (t : Tree ℕ) (m : ℕ) :
    (∑ a ∈ Finset.range (totalLength t * m + 1),
      (massMarkedTable (f a) t m).coeff a) / (population t).choose m =
      expectation t m (fun s => weight (f (mass t s)) t s) := by
  classical
  simp_rw [mass_marked_coefficient]
  rw [Finset.sum_comm]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hc : s.card = m
  · rw [if_pos hc]
    calc
      _ = if s.card = m ∧ mass t s = mass t s then
          weight (f (mass t s)) t s else 0 := by
        apply Finset.sum_eq_single (mass t s)
        · intro a ha hne
          simp [Ne.symm hne]
        · intro hn
          exfalso
          apply hn
          have hb := mass_le_total_length t s
          rw [hc] at hb
          simpa only [Finset.mem_range, Nat.lt_succ_iff] using hb
      _ = _ := by simp [hc]
  · simp [hc]

/-- All real raw moments of sample-normalized order one on rational nonclock trees. -/
theorem hill_one_general_moment_exact (t : Tree ℕ) (m : ℕ) (r : ℝ) :
    hillOneGeneralMoment t m r =
      expectation t m (fun s => (hillOneGeneral t m s) ^ r) := by
  rw [hillOneGeneralMoment, conditioned_weight_exact]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs
  · dsimp only
    rw [weight_exp_energy]
    simp only [hillOneGeneral, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rw [mul_comm]
  · rfl

/-- The first two conditioned moments give the exact nonclock order-one variance. -/
theorem hill_one_general_variance_exact (t : Tree ℕ) (m : ℕ) :
    variance t m (hillOneGeneral t m) =
      hillOneGeneralMoment t m 2 - (hillOneGeneralMoment t m 1) ^ 2 := by
  rw [hill_one_general_moment_exact, hill_one_general_moment_exact]
  simp [variance, Real.rpow_two]

end HillRarefaction
