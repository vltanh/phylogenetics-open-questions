module

public import NeymanSiteClasses.Defs

@[expose] public section

namespace NeymanSiteClasses

open scoped BigOperators

theorem distinct_pattern {A : Type} [DecidableEq A] (a b c : A) :
    pattern (a, b, c) = 4 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;>
    simp [pattern, hab, hac, hbc]
  simp [Ne.symm hbc]

theorem cell_mass_normalized {A : Type} [Fintype A] [DecidableEq A]
    (p : A × A × A → ℝ) (hn : ∑ x, p x = 1) :
    ∑ h, cellMass p h = 1 := by
  rw [← hn]
  exact Finset.sum_fiberwise Finset.univ pattern p

theorem mixture_pushforward {A G : Type} [Fintype A] [DecidableEq A] [Fintype G]
    (w : G → ℝ) (p : G → A × A × A → ℝ) (h : Pattern) :
    cellMass (fun x => ∑ g, w g * p g x) h = ∑ g, w g * cellMass (p g) h := by
  unfold cellMass
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem ordered_count_likelihood (n : ℕ) (p : Pattern → ℝ) (sample : Fin n → Pattern) :
    ∏ i, p (sample i) = ∏ h, p h ^ counts sample h := by
  rw [← Finset.prod_fiberwise' Finset.univ sample p]
  simp [counts, Finset.prod_const]

theorem single_count_law (n : ℕ) (p : Pattern → ℝ) (v : Pattern → ℕ) :
    (∑ sample ∈ countFiber n v, ∏ i, p (sample i)) = countMass n p v := by
  rw [countMass, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro sample hm
  have hv : counts sample = v := (Finset.mem_filter.mp hm).2
  rw [ordered_count_likelihood, hv]

theorem observed_classes_law {G : Type} [Fintype G] [DecidableEq G]
    (n : G → ℕ) (p : G → Pattern → ℝ) (v : G → Pattern → ℕ) :
    (∑ samples ∈ Fintype.piFinset (fun g => countFiber (n g) (v g)),
      ∏ g, ∏ i, p g (samples g i)) = ∏ g, countMass (n g) (p g) (v g) := by
  calc
    _ = ∏ g, ∑ row ∈ countFiber (n g) (v g), ∏ i, p g (row i) :=
      (Finset.prod_univ_sum (fun g => countFiber (n g) (v g))
        (fun g (row : Fin (n g) → Pattern) => ∏ i, p g (row i))).symm
    _ = _ := Finset.prod_congr rfl fun g _ => single_count_law (n g) (p g) (v g)

theorem latent_ordered_law {G : Type} [Fintype G]
    (n : ℕ) (w : G → ℝ) (p : G → Pattern → ℝ) (sample : Fin n → Pattern) :
    (∑ latent : Fin n → G, ∏ i, w (latent i) * p (latent i) (sample i)) =
      ∏ i, ∑ g, w g * p g (sample i) := by
  classical
  exact (Fintype.prod_sum (fun i g => w g * p g (sample i))).symm

theorem latent_count_law {G : Type} [Fintype G]
    (n : ℕ) (w : G → ℝ) (p : G → Pattern → ℝ) (v : Pattern → ℕ) :
    (∑ sample ∈ countFiber n v,
      ∑ latent : Fin n → G, ∏ i, w (latent i) * p (latent i) (sample i)) =
      countMass n (fun h => ∑ g, w g * p g h) v := by
  simp_rw [latent_ordered_law]
  exact single_count_law n (fun h => ∑ g, w g * p g h) v

end NeymanSiteClasses
