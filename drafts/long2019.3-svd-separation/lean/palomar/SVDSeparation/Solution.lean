import SVDSeparation.Models

namespace SVDSeparationChallenge
open SVDSeparation

theorem contrast_lipschitz (p q : Tensor) : |contrast p - contrast q| ≤ 2 * tv p q := by
  exact SVDSeparation.contrast_lipschitz p q

theorem pairGram_nonnegative {p : Tensor} (hp : PairGram p) : nonnegativeContrast p := by
  exact SVDSeparation.pairGram_nonnegative hp

theorem negative_contrast_distance {p q : Tensor} {a : ℝ}
    (hp : contrast p = -a) (hq : nonnegativeContrast q) : a / 2 ≤ tv p q := by
  exact SVDSeparation.negative_contrast_distance hp hq

theorem recode_rankDistances (e : Equiv.Perm State) (p : Tensor) (r : ℕ) :
    rankDistances r (flat0 (recode e p)) = rankDistances r (flat0 p) ∧
    rankDistances r (flat1 (recode e p)) = rankDistances r (flat1 p) ∧
    rankDistances r (flat2 (recode e p)) = rankDistances r (flat2 p) := by
  exact SVDSeparation.recode_rankDistances e p r

theorem recode_ranks (e : Equiv.Perm State) (p : Tensor) :
    (flat0 (recode e p)).rank = (flat0 p).rank ∧
    (flat1 (recode e p)).rank = (flat1 p).rank ∧
    (flat2 (recode e p)).rank = (flat2 p).rank := by
  exact SVDSeparation.recode_ranks e p

theorem flip_contrast (p : Tensor) : contrast (recode flip p) = -contrast p := by
  exact SVDSeparation.flip_contrast p

theorem spectral_collision_distance (p q : Tensor) (hq : nonnegativeContrast q) :
    contrast p / 2 ≤ tv (recode flip p) q := by
  exact SVDSeparation.spectral_collision_distance p q hq

theorem empirical_recode (e : Equiv.Perm State) {n : ℕ} (data : Fin n → Pattern) :
    empirical (fun t => liftPattern e.symm (data t)) = recode e (empirical data) := by
  exact SVDSeparation.empirical_recode e data

theorem empirical_procedure_invariant {O : Type*}
    (procedure : (ℕ → Set ℝ × Set ℝ × Set ℝ) → O)
    (e : Equiv.Perm State) {n : ℕ} (data : Fin n → Pattern) :
    procedure (spectralSummary (empirical (fun t => liftPattern e.symm (data t)))) =
      procedure (spectralSummary (empirical data)) := by
  exact SVDSeparation.empirical_procedure_invariant procedure e data

theorem jcStar_pairGram (b : ℝ) : PairGram (jcStar b) := by
  exact SVDSeparation.jcStar_pairGram b

theorem jcStar_contrast (b : ℝ) : contrast (jcStar b) = b^2 := by
  exact SVDSeparation.jcStar_contrast b

theorem jcStar_collision {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Probability (jcStar b) ∧ FullSupport (jcStar b) ∧
    Probability (recode flip (jcStar b)) ∧ FullSupport (recode flip (jcStar b)) ∧
    (∀ q : Tensor, PairGram q → b^2 / 2 ≤ tv (recode flip (jcStar b)) q) ∧
    (∀ r : ℕ,
      rankDistances r (flat0 (recode flip (jcStar b))) = rankDistances r (flat0 (jcStar b)) ∧
      rankDistances r (flat1 (recode flip (jcStar b))) = rankDistances r (flat1 (jcStar b)) ∧
      rankDistances r (flat2 (recode flip (jcStar b))) = rankDistances r (flat2 (jcStar b))) := by
  exact SVDSeparation.jcStar_collision hb hb1

theorem obstruction_probability {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Probability (obstruction a) ∧ FullSupport (obstruction a) := by
  exact SVDSeparation.obstruction_probability ha ha1

theorem obstruction_marginals (a : ℝ) (i : State) :
    marginal0 (obstruction a) i = 1/4 ∧ marginal1 (obstruction a) i = 1/4 ∧
    marginal2 (obstruction a) i = 1/4 ∧ marginal3 (obstruction a) i = 1/4 := by
  exact SVDSeparation.obstruction_marginals a i

theorem obstruction_ranks (a : ℝ) :
    (flat0 (obstruction a)).rank ≤ 2 ∧ (flat1 (obstruction a)).rank ≤ 2 ∧
    (flat2 (obstruction a)).rank ≤ 2 := by
  exact SVDSeparation.obstruction_ranks a

theorem obstruction_contrast (a : ℝ) : contrast (obstruction a) = -a := by
  exact SVDSeparation.obstruction_contrast a

theorem obstruction_exact_Gram_distance {a : ℝ} (ha : 0 ≤ a) :
    IsLeast {d : ℝ | ∃ q : Tensor, Probability q ∧ PairGram q ∧
      tv (obstruction a) q = d} (a / 2) := by
  exact SVDSeparation.obstruction_exact_Gram_distance ha

end SVDSeparationChallenge
