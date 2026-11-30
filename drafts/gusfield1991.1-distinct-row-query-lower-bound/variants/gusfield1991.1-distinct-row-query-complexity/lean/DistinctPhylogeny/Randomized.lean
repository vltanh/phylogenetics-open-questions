module

public import DistinctPhylogeny.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace DistinctPhylogeny

theorem query_error_cover {S R C : Type*} [Fintype S]
    [DecidableEq R] [DecidableEq C] (F : S → QueryTree (C × R))
    (M : Data R C) (p : C × R) :
    Fintype.card S ≤ (Finset.univ.filter (fun s => p ∈ (F s).probes (input M))).card +
      (errorSeeds F (input M) true).card + (errorSeeds F (input (flip M p)) false).card := by
  classical
  let A : Finset S := Finset.univ.filter (fun s => p ∈ (F s).probes (input M))
  let B := errorSeeds F (input M) true
  let C := errorSeeds F (input (flip M p)) false
  have hcover : Finset.univ ⊆ A ∪ (B ∪ C) := by
    intro s _
    by_cases hp : p ∈ (F s).probes (input M)
    · simp [A, hp]
    by_cases hb : (F s).eval (input M) = true
    · have hagree : (F s).eval (input M) = (F s).eval (input (flip M p)) := by
        apply QueryTree.eval_eq_of_agree
        intro q hq
        exact (flip_away M p q (by intro h; subst q; exact hp hq)).symm
      have hc : (F s).eval (input (flip M p)) ≠ false := by rw [← hagree, hb]; decide
      simp [C, errorSeeds, hc]
    · simp [B, errorSeeds, hb]
  calc
    Fintype.card S = (Finset.univ : Finset S).card := rfl
    _ ≤ (A ∪ (B ∪ C)).card := Finset.card_le_card hcover
    _ ≤ A.card + (B ∪ C).card := Finset.card_union_le A (B ∪ C)
    _ ≤ A.card + (B.card + C.card) := Nat.add_le_add_left (Finset.card_union_le B C) _
    _ = _ := by simp [A, B, C, Nat.add_assoc]

theorem probe_incidence_bound {S Q : Type*} [Fintype S] [DecidableEq Q]
    (F : S → QueryTree Q) (x : Q → Bool) (A : Finset Q) :
    (∑ p ∈ A, (Finset.univ.filter (fun s => p ∈ (F s).probes x)).card) ≤
      totalProbes F x := by
  classical
  unfold totalProbes
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  have hsub : A.filter (fun p => p ∈ (F s).probes x) ⊆ (F s).probes x := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using Finset.card_le_card hsub

theorem randomized_sensitive_bound {S R C : Type*} [Fintype S] [Fintype R]
    [DecidableEq R] [DecidableEq C] (F : S → QueryTree (C × R)) (err : ℕ)
    (hF : ErrorBound F err) (M : Data R C) (hd : DistinctRows M) (hc : Compatible M)
    (A : Finset (C × R))
    (hA : ∀ p ∈ A, DistinctRows (flip M p) ∧ ¬Compatible (flip M p)) :
    Fintype.card S * A.card ≤ totalProbes F (input M) + (err + err) * A.card := by
  classical
  have hbase : (errorSeeds F (input M) true).card ≤ err := hF M hd true (by simp [hc])
  have hcell : ∀ p ∈ A,
      Fintype.card S ≤ (Finset.univ.filter (fun s => p ∈ (F s).probes (input M))).card +
        (err + err) := by
    intro p hp
    have hbad := hF (flip M p) (hA p hp).1 false (by simp [(hA p hp).2])
    have hcover := query_error_cover F M p
    omega
  have hsum := Finset.sum_le_sum hcell
  simp only [Finset.sum_const, Finset.sum_add_distrib, Nat.nsmul_eq_mul] at hsum
  have hinc := probe_incidence_bound F (input M) A
  have hmul := Nat.add_le_add_right hinc (A.card * (err + err))
  simpa only [Nat.mul_comm] using hsum.trans hmul

theorem randomized_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err) :
    Fintype.card S * ((k + 2 + e) * (k + 1) - 1) ≤
      totalProbes F (input (staircase k e)) +
        (err + err) * ((k + 2 + e) * (k + 1) - 1) := by
  have hs := randomized_sensitive_bound F err hF (staircase k e)
    (staircase_distinct k e) (staircase_compatible k e) (criticalCells k e)
    (staircase_sensitive k e)
  have hcount := criticalCells_count k e
  have heq : (criticalCells k e).card = (k + 2 + e) * (k + 1) - 1 := by omega
  simpa only [heq] using hs

theorem randomized_one_third_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err)
    (herr : 3 * err ≤ Fintype.card S) :
    Fintype.card S * ((k + 2 + e) * (k + 1) - 1) ≤
      3 * totalProbes F (input (staircase k e)) := by
  let z := (k + 2 + e) * (k + 1) - 1
  have h := randomized_lower_bound k e err F hF
  have he := Nat.mul_le_mul_right z herr
  change Fintype.card S * z ≤ totalProbes F (input (staircase k e)) + (err + err) * z at h
  simp only [Nat.add_mul] at h
  simp only [Nat.mul_assoc] at he
  change Fintype.card S * z ≤ _
  omega

theorem randomized_uniform_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err)
    (herr : 3 * err ≤ Fintype.card S) :
    Fintype.card S * ((k + 3) * (k + 2 + e)) ≤
      18 * totalProbes F (input (staircase k e)) := by
  have hcount := criticalCells_count k e
  have heq : (k + 2 + e) * (k + 1) - 1 = (criticalCells k e).card := by omega
  have hthird := randomized_one_third_lower_bound k e err F hF herr
  rw [heq] at hthird
  calc
    Fintype.card S * ((k + 3) * (k + 2 + e)) ≤
        Fintype.card S * (6 * (criticalCells k e).card) :=
      Nat.mul_le_mul_left _ (criticalCells_sixth k e)
    _ = 6 * (Fintype.card S * (criticalCells k e).card) := by
      rw [Nat.mul_left_comm]
    _ ≤ 6 * (3 * totalProbes F (input (staircase k e))) := Nat.mul_le_mul_left 6 hthird
    _ = 18 * totalProbes F (input (staircase k e)) := by omega

end DistinctPhylogeny
