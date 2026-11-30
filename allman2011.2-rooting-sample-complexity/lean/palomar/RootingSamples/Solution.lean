import RootingSamples.Main

open scoped BigOperators
open RootingSamples

namespace RootingSamplesChallenge

variable {α : Type*} [Fintype α]

theorem cell_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 ≤ Small X Y r ∧ 0 ≤ Common X Y r ∧ 0 ≤ Major X Y r ∧
    X * Y / 18 ≤ Low X Y r ∧ Low X Y r ≤ High X Y r ∧
    0 ≤ Gap X Y r ∧ Low X Y r + Gap X Y r ≤ X * Y / 6 := by
  exact RootingSamples.cell_bounds h

theorem left_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (leftLaw X Y r) := by
  exact RootingSamples.left_distribution h

theorem right_distribution {X Y r : ℝ} (h : Valid X Y r) :
    Distribution (rightLaw X Y r) := by
  exact RootingSamples.right_distribution h

theorem signal_bounds {X Y r : ℝ} (h : Valid X Y r) :
    0 < Signal X Y r ∧ Signal X Y r ≤ 1 := by
  exact RootingSamples.signal_bounds h

theorem gap_signal_identity (X Y r : ℝ) :
    324 * Gap X Y r ^ 2 = X * Y * Signal X Y r := by
  exact RootingSamples.gap_signal_identity X Y r

theorem exact_affinity {X Y r : ℝ} (h : Valid X Y r) :
    Affinity (leftLaw X Y r) (rightLaw X Y r) = 1 - Deficit X Y r := by
  exact RootingSamples.exact_affinity h

theorem deficit_bounds {X Y r : ℝ} (h : Valid X Y r) :
    Signal X Y r / 108 ≤ Deficit X Y r ∧
    Deficit X Y r ≤ Signal X Y r / 24 := by
  exact RootingSamples.deficit_bounds h

theorem affinity_bounds {X Y r : ℝ} (h : Valid X Y r) :
    1 - Signal X Y r / 24 ≤ Affinity (leftLaw X Y r) (rightLaw X Y r) ∧
    Affinity (leftLaw X Y r) (rightLaw X Y r) ≤ 1 - Signal X Y r / 108 := by
  exact RootingSamples.affinity_bounds h

theorem sample_distribution {p : α → ℝ} (hp : Distribution p) (n : ℕ) :
    Distribution (sampleLaw p n) := by
  exact RootingSamples.sample_distribution hp n

theorem sample_affinity {p q : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∀ n : ℕ, Affinity (sampleLaw p n) (sampleLaw q n) = Affinity p q ^ n := by
  exact RootingSamples.sample_affinity hp hq

theorem sample_all_tests_lower {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (n : ℕ)
    (t : Sample α n → ℝ) (ht : Test t) :
    Affinity p q ^ (2 * n) / 4 ≤ WorstError (sampleLaw p n) (sampleLaw q n) t := by
  exact RootingSamples.sample_all_tests_lower hp hq n t ht

theorem sample_likelihood_bounds {p q : α → ℝ}
    (hp : Distribution p) (hq : Distribution q) (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hex : ∀ i, q i = p (e i)) (n : ℕ) :
    Affinity p q ^ (2 * n) / 4 ≤
      WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ∧
    WorstError (sampleLaw p n) (sampleLaw q n)
        (likelihoodTest (sampleLaw p n) (sampleLaw q n)) ≤ Affinity p q ^ n / 2 := by
  exact RootingSamples.sample_likelihood_bounds hp hq e he hex n

theorem symmetric_likelihood_minimax {p q : α → ℝ} (e : α ≃ α)
    (he : ∀ i, e (e i) = i) (hq : ∀ i, q i = p (e i)) :
    WorstError p q (likelihoodTest p q) = BayesError p q := by
  exact RootingSamples.symmetric_likelihood_minimax e he hq

theorem root_sample_lower {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Signal X Y r / 24) ^ (2 * m) / 4 ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  exact RootingSamples.root_sample_lower h m t ht

theorem root_sample_upper {X Y r : ℝ} (h : Valid X Y r) (m : ℕ) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  exact RootingSamples.root_sample_upper h m

theorem root_likelihood_minimax {X Y r : ℝ} (h : Valid X Y r) (m : ℕ)
    (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤
      WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m) t := by
  exact RootingSamples.root_likelihood_minimax h m t ht

theorem branch_parameters_valid {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Valid (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) := by
  exact RootingSamples.branch_parameters_valid hx hy hz

theorem signal_in_branch_lengths (x y z : ℝ) :
    Signal (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z)) =
      Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 := by
  exact RootingSamples.signal_in_branch_lengths x y z

theorem positive_branch_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t) :
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 24) ^ (2 * m) / 4 ≤
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m) t := by
  exact RootingSamples.positive_branch_lower hx hy hz m t ht

theorem positive_branch_upper {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (m : ℕ) :
    WorstError
      (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
      (likelihoodTest
        (sampleLaw (leftLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)
        (sampleLaw (rightLaw (Real.exp (-x)) (Real.exp (-y)) (1 - Real.exp (-6 * z))) m)) ≤
    (1 - Real.exp (-(x + 5 * y)) * (1 - Real.exp (-6 * z)) ^ 2 / 108) ^ m / 2 := by
  exact RootingSamples.positive_branch_upper hx hy hz m

theorem negative_log_bounds {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u / (1 - u) := by
  exact RootingSamples.negative_log_bounds hu hu1

theorem necessary_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ) (t : Sample (Fin 15) m → ℝ) (ht : Test t)
    (herr : WorstError (sampleLaw (leftLaw X Y r) m)
      (sampleLaw (rightLaw X Y r) m) t ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 24)) ≤ (m : ℝ) := by
  exact RootingSamples.necessary_sample_count h hη m t ht herr

theorem sufficient_sample_count {X Y r η : ℝ} (h : Valid X Y r) (hη : 0 < η)
    (m : ℕ)
    (hm : Real.log (1 / (2 * η)) / (-Real.log (1 - Signal X Y r / 108)) ≤ (m : ℝ)) :
    WorstError (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)
      (likelihoodTest (sampleLaw (leftLaw X Y r) m) (sampleLaw (rightLaw X Y r) m)) ≤ η := by
  exact RootingSamples.sufficient_sample_count h hη m hm

end RootingSamplesChallenge
