module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace AnnotationLikelihood

variable {F T X Y : Type*}

noncomputable def average [Fintype F] (π u : F → ℝ) : ℝ :=
  ∑ a, π a * u a

noncomputable def pairLikelihood [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ) : ℝ :=
  ∑ a, ∑ b, π a * u a * P a b * v b

noncomputable def twoBranches [Fintype F]
    (π : F → ℝ) (Left Right : F → F → ℝ) (u v : F → ℝ) : ℝ :=
  ∑ r, π r * (∑ a, Left r a * u a) * (∑ b, Right r b * v b)

noncomputable def mixture [Fintype T] (ξ L k : T → ℝ) : ℝ :=
  ∑ t, ξ t * L t * k t

noncomputable def timePosterior [Fintype T] (ξ L : T → ℝ) (t : T) : ℝ :=
  ξ t * L t / (∑ s, ξ s * L s)

noncomputable def correction [Fintype T] (ξ L k : T → ℝ) (u v : ℝ) : ℝ :=
  (∑ t, timePosterior ξ L t * k t) / (u * v)

noncomputable def observationInformation [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) : ℝ :=
  ∑ x, ∑ y, if joint x y = 0 then 0 else
    joint x y * Real.log (joint x y / (p x * q y))

end AnnotationLikelihood
-- END SHARED DEFINITIONS

open scoped BigOperators

namespace AnnotationLikelihoodChallenge

open AnnotationLikelihood

variable {F T J X Y : Type*}

theorem reversible_branches [Fintype F]
    (π : F → ℝ) (Left Right Total : F → F → ℝ) (u v : F → ℝ)
    (detailed : ∀ a b, π a * Left a b = π b * Left b a)
    (compose : ∀ a b, Total a b = ∑ c, Left a c * Right c b) :
    twoBranches π Left Right u v = pairLikelihood π Total u v := by
  sorry

theorem unchanged_marginals [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ)
    (rows : ∀ a, (∑ b, P a b) = 1)
    (stationary : ∀ b, (∑ a, π a * P a b) = π b) :
    pairLikelihood π P u (fun _ => 1) = average π u ∧
      pairLikelihood π P (fun _ => 1) v = average π v := by
  sorry

theorem mixture_factorization [Fintype T] (ξ L k : T → ℝ)
    (seqNull u v : ℝ) (h0 : seqNull ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hSum : (∑ t, ξ t * L t) ≠ 0) :
    mixture ξ L k / (seqNull * u * v) =
      ((∑ t, ξ t * L t) / seqNull) * correction ξ L k u v := by
  sorry

theorem missing_cancels [Fintype T] (ξ L : T → ℝ) (hSum : (∑ t, ξ t * L t) ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    correction ξ L (fun _ => μ) μ 1 = 1 ∧
      correction ξ L (fun _ => μ) 1 μ = 1 := by
  sorry

theorem mixed_spectrum [Fintype T] [Fintype J] (ξ L k : T → ℝ)
    (a b : J → ℝ) (decay : T → J → ℝ) (μ ν : ℝ) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hSum : (∑ t, ξ t * L t) ≠ 0)
    (spectral : ∀ t, k t = μ * ν + ∑ j, decay t j * a j * b j) :
    correction ξ L k μ ν = 1 +
      (∑ j, (∑ t, timePosterior ξ L t * decay t j) * a j * b j) / (μ * ν) := by
  sorry

theorem spectral_bound [Fintype J] (m a b : J → ℝ) (bound : ℝ)
    (hb : 0 ≤ bound) (decay_bound : ∀ j, 0 ≤ m j ∧ m j ≤ bound) :
    |∑ j, m j * a j * b j| ≤
      bound * Real.sqrt ((∑ j, a j ^ 2) * (∑ j, b j ^ 2)) := by
  sorry

theorem expected_log_evidence [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (nonneg : ∀ x y, 0 ≤ joint x y) (p_pos : ∀ x, 0 < p x) (q_pos : ∀ y, 0 < q y)
    (p_marginal : ∀ x, (∑ y, joint x y) = p x)
    (q_marginal : ∀ y, (∑ x, joint x y) = q y)
    (psum : (∑ x, p x) = 1) (qsum : (∑ y, q y) = 1) :
    0 ≤ observationInformation joint p q := by
  sorry

end AnnotationLikelihoodChallenge
