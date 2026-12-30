module

public import SilentCodonRates.Defs

@[expose] public section

set_option autoImplicit false

namespace SilentCodonRates

open scoped BigOperators

theorem standard_partitions :
    Fintype.card Codon = 61 ∧ Fintype.card Block = 45 ∧
      (∀ c d : Codon, block c = block d → translate c = translate d) := by
  sorry

theorem reversible_single_nucleotide_generator
    (r : Prefix → ℝ) (hr : ∀ u, 0 < r u) :
    Probability uniform ∧
      (∀ c, ∑ d, generator r c d = 0) ∧
      (∀ c d, c ≠ d → (0 < generator r c d ↔ hamming c d = 1)) ∧
      (∀ c d, c ≠ d → 0 ≤ generator r c d) ∧
      (∀ c d, uniform c * generator r c d = uniform d * generator r d c) ∧
      (∀ c d : Codon, Relation.ReflTransGen (fun a b : Codon => hamming a b = 1) c d) := by
  sorry

theorem nonsynonymous_rates_fixed (r s : Prefix → ℝ)
    (c d : Codon) (h : translate c ≠ translate d) :
    generator r c d = generator s c d := by
  sorry

theorem common_quotient :
    ∃ R : Matrix Block Block ℝ,
      (∀ r, generator r * indicator = indicator * R) ∧
      (∀ r t, transition (generator r) t * indicator = indicator * transition R t) := by
  sorry

theorem protein_pattern_law (r s : ℕ → Prefix → ℝ) (root : Codon → ℝ)
    (_hr : ∀ e u, 0 < r e u) (_hs : ∀ e u, 0 < s e u)
    (_hroot : Probability root) (tree : ObservedTree) :
    patternLikelihood r root tree = patternLikelihood s root tree := by
  sorry

theorem stationary_expected_count (r : Prefix → ℝ) (_hr : ∀ u, 0 < r u)
    (t : ℝ) (_ht : 0 ≤ t) :
    meanCount (generator r) uniform t = (2 * t / 61) * (247 + ∑ u, r u) := by
  sorry

theorem stationary_expected_count_range (t : ℝ) (ht : 0 < t) (y : ℝ) :
    (∃ r : Prefix → ℝ, (∀ u, 0 < r u) ∧ meanCount (generator r) uniform t = y) ↔
      494 * t / 61 < y := by
  sorry

theorem calibrated_histogram_correction (n : ℕ) (p m : Fin 4 → ℝ) (h : Fin 4 → ℕ)
    (hp : Probability p) (hzero : ∀ k, p k = 0 → m k = 0)
    (hobserved : 0 < histMass n p h) :
    histFirstMoment n p m h / histMass n p h =
      ∑ k ∈ Finset.univ.filter (fun k => 0 < p k), (h k : ℝ) * (m k / p k) := by
  sorry

end SilentCodonRates
