import GammaCoxPIP.Core

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace GammaCoxPIP

noncomputable section

variable {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A] {T : Tree m}

theorem column_factorization (M : Model T A) (r : Fin m → ℝ)
    (c : Column m A) (v : Fin m) (hv : IsMRCA T c v) :
    markIntensity M r c = factor M c v * incoming M r v := by
  sorry

theorem tilted_moment (M : Model T A) (P : Prior m) (n : Fin m → ℕ) :
    (∫ r, (∏ v, (incoming M r v) ^ n v) ∂(gammaLaw P (visible M))) =
      (message M P n T.root).eval 0 := by
  sorry

theorem message_degree_and_sign (M : Model T A) (P : Prior m) (n : Fin m → ℕ)
    (v : Fin m) :
    (message M P n v).natDegree ≤ ∑ w ∈ Finset.univ.filter (ancestor T v), n w ∧
      ∀ j, 0 ≤ (message M P n v).coeff j := by
  sorry

theorem exact_likelihood (M : Model T A) (P : Prior m) (cs : List (Column m A))
    (locations : List (Fin m)) (h : sameMRCA cs locations T) :
    marginal M P cs = marginalFormula M P cs locations := by
  sorry

theorem concatenate_blocks (M : ℕ → Model T A) (P : ℕ → Prior m)
    (cs : List (Column m A)) (k : ℕ) :
    let score := fun j h i => marginal (M j) (P j) ((cs.take i).drop h)
    blockStep score k cs.length = endpointSum score k cs.length := by
  sorry

end
end GammaCoxPIP
