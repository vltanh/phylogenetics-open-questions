module
public import SnpOracleNoise.Main
public section

namespace SnpOracleNoiseChallenge
open SnpOracleNoise Finset Filter Topology MvPolynomial
open scoped Classical

section
theorem acceptance_overlap {t u eta : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (he₀ : 0 ≤ eta) (he₁ : eta ≤ 1) :
    (∃ f g : ℝ, 0 ≤ f ∧ f ≤ eta ∧ 0 ≤ g ∧ g ≤ eta ∧
      t+f*(1-t) = u+g*(1-u)) ↔ |t-u| ≤ eta * (1-min t u) :=
  SnpOracleNoise.acceptance_overlap ht₀ ht₁ hu₀ hu₁ he₀ he₁
end

section
theorem reset_probabilities (alternate : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (x : Pattern) :
    rawMass alternate tau 0 x = 1/(4:ℝ)^4 ∧
      conditionalSnp alternate tau 0 x =
        if solo x then (1-3*tau/4)^2/4
        else if internalPattern alternate x then distinguishingMass tau else 0 :=
  SnpOracleNoise.reset_probabilities alternate tau ht ht' x
end

section
theorem raw_normalized (alt : Bool) (t l : ℝ) :
    ∑ x, rawMass alt t l x = 1 :=
  SnpOracleNoise.raw_normalized alt t l
end

section
theorem snp_range (alt : Bool) (t l : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hl' : l < 1) (x : Pattern) :
    0 < rawMass alt t l x ∧ 0 ≤ genuineMass alt t l x ∧
      genuineMass alt t l x ≤ rawMass alt t l x :=
  SnpOracleNoise.snp_range alt t l ht ht' hl hl' x
end

section
theorem observed_law (alt : Bool) (t l : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hl' : l < 1) (f : Pattern → ℝ) (hf : admissibleOracle 1 f) :
    isLaw (observedMass alt t l f) :=
  SnpOracleNoise.observed_law alt t l ht ht' hl hl' f hf
end

section
theorem exact_cap (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₀ : 0 ≤ eta) (he₁ : eta ≤ 1) :
    (∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
      observedMass false tau 0 f = observedMass true tau 0 g) ↔
      distinguishingMass tau ≤ eta :=
  SnpOracleNoise.exact_cap tau eta ht ht' he₀ he₁
end

section
theorem arbitrarily_small_noise (eta : ℝ) (he : 0 < eta) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1/2 ∧
      admissibleOracle eta (resetFalse false tau) ∧
      admissibleOracle eta (resetFalse true tau) ∧
      observedMass false tau 0 (resetFalse false tau) =
        observedMass true tau 0 (resetFalse true tau) :=
  SnpOracleNoise.arbitrarily_small_noise eta he
end

section
theorem sharp_margin (alternate : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2) :
    let a := 12 / (4 : ℝ)^4 * distinguishingMass tau
    (∑ x : Pattern, if internalPattern alternate x then genuineMass alternate tau 0 x else 0) = a ∧
    (∑ x : Pattern, (observedMass alternate tau 0 (resetFalse alternate tau) (x, true) -
      genuineMass alternate tau 0 x)) = a :=
  SnpOracleNoise.sharp_margin alternate tau ht ht'
end

section
theorem raw_variation (tau lambda : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (hl : 0 ≤ lambda) (hl' : lambda ≤ 1) :
    tv (rawMass false tau lambda) (rawMass true tau lambda) =
      (1 - (1-tau)^2) * (3/8) * lambda^2 * (3-lambda^2) :=
  SnpOracleNoise.raw_variation tau lambda ht ht' hl hl'
end

section
theorem overlap {Ω : Type} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r) :
    ∑ i, min (p i) (r i) = 1 - tv p r :=
  SnpOracleNoise.overlap p r hp hr
end

section
theorem normalized {Ω : Type} [Fintype Ω] (ℓ : ℕ) (p : Ω → ℝ)
    (hp : isLaw p) : isLaw (productLaw ℓ p) :=
  SnpOracleNoise.normalized ℓ p hp
end

section
theorem productsTV {Ω : Type} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r)
    (ℓ : ℕ) : tv (productLaw ℓ p) (productLaw ℓ r) ≤
      1 - (1 - tv p r)^ℓ :=
  SnpOracleNoise.productsTV p r hp hr ℓ
end

section
theorem testing_overlap {k : ℕ} {p q : Observation → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (test : (Fin k → Observation) → Bool → ℝ) (htest : randomizedTest test) :
    (1 - tv p q)^k / 2 ≤ max (testError false p test) (testError true q test) :=
  SnpOracleNoise.testing_overlap hp hq hp₁ hq₁ test htest
end

section
theorem testing_bound {k : ℕ} {p q : Observation → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (test : (Fin k → Observation) → Bool → ℝ) (htest : randomizedTest test) :
    max 0 (1 - k*tv p q) / 2 ≤ max (testError false p test) (testError true q test) :=
  SnpOracleNoise.testing_bound hp hq hp₁ hq₁ test htest
end

section
theorem finite_branch_exact (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
          tv (observedMass false tau lambda f) (observedMass true tau lambda g) =
            (1 - (1-tau)^2) * (3/8) * lambda^2 * (3-lambda^2) :=
  SnpOracleNoise.finite_branch_exact tau eta ht ht' he₁ he
end

section
theorem finite_branch_pair (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
          tv (observedMass false tau lambda f) (observedMass true tau lambda g) ≤ 6*lambda^2 :=
  SnpOracleNoise.finite_branch_pair tau eta ht ht' he₁ he
end

section
theorem recover_filter {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) (hk : 0 < k)
    (law : SplitOutcome U → ℝ) (S : Finset U) (a b : ℝ) (hgap : b < a)
    (hnonnegative : ∀ x, 0 ≤ law x) (hnorm : ∑ x, law x = 1)
    (htrue : ∀ s ∈ S, a ≤ law (some (true, s)))
    (hout : ∀ s ∉ S, law (some (true, s)) = 0)
    (hfalse : allFalseMass law ≤ b) :
    failureMass k law S ((a+b)/2) ≤ (S.card+1 : ℝ) *
      Real.exp (-((k : ℝ)*(a-b)^2)/2) :=
  SnpOracleNoise.recover_filter k hk law S a b hgap hnonnegative hnorm htrue hout hfalse
end

section
theorem two_change_bound {D : ℕ} (mu : ℝ) (w : (Fin D → Bool) → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hpair : ∀ i j : Fin D, i < j →
      (∑ x : Fin D → Bool, if x i = true ∧ x j = true then w x else 0) ≤ mu^2) :
    (∑ x : Fin D → Bool,
      if 2 ≤ (Finset.univ.filter (fun i => x i = true)).card then w x else 0) ≤
      (Nat.choose D 2 : ℝ) * mu^2 :=
  SnpOracleNoise.two_change_bound mu w hw hpair
end

section
theorem frequency_control {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (k : ℕ) (hk : 0 < k) (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ε : ℝ) (he : 0 < ε) (bad : (Fin k → Ω) → Prop) [DecidablePred bad]
    (ok : ∀ x, (∀ i, |((∑ j, if x j = i then (1:ℝ) else 0) / k) - p i| ≤ ε) → ¬bad x) :
    (∑ x : Fin k → Ω, if bad x then iidMass p x else 0) ≤
      2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (k:ℝ) * ε^2) :=
  SnpOracleNoise.frequency_control k hk p hp hs ε he bad ok
end

section
theorem separation_by_contrast {U : Type} (S : Set U) (p y : U → ℝ)
    (α : ℝ) (hp : ∀ i, 0 ≤ p i) (hi : ∀ i ∈ S, α * p i < y i)
    (ho : ∀ i ∉ S, y i = α * p i)
    (anchor : ∃ j ∉ S, 0 < p j) (i : U) :
    i ∈ S ↔ ∃ j, 0 < y i * p j - p i * y j :=
  SnpOracleNoise.separation_by_contrast S p y α hp hi ho anchor i
end

section
theorem robust_contrast {U : Type} (S : Set U) (p y u v : U → ℝ)
    (α ε : ℝ) (he : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (closeP : ∀ i, |u i - p i| ≤ ε) (closeY : ∀ i, |v i - y i| ≤ ε)
    (hylo : ∀ i, α * p i ≤ y i)
    (ho : ∀ i ∉ S, y i = α * p i)
    (anchor : ∃ j ∉ S, 0 < p j ∧ ∀ i ∈ S, 8 * ε < (y i - α * p i) * p j)
    (i : U) :
    i ∈ S ↔ ∃ j, 4 * ε < v i * u j - u i * v j :=
  SnpOracleNoise.robust_contrast S p y u v α ε he hp hy hu hv closeP closeY hylo ho anchor i
end

section
theorem polynomial_bound {Ω : Type} (P : MvPolynomial Ω ℝ) (p : Ω → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Ω → ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (∀ i, |q i - p i| ≤ ε) → |eval q P - eval p P| ≤ L * ε :=
  SnpOracleNoise.polynomial_bound P p
end

section
theorem sign_sample_bound {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (hp : isLaw p) (k : ℕ) (hk : 0 < k) (t ε : ℝ)
    (ht : 0 ≤ t) (he : 0 < ε)
    (small : ∀ q : Ω → ℝ, (∀ i, |q i - p i| ≤ ε) →
      ∀ j, |eval q (P j) - eval p (P j)| ≤ t)
    (gap : ∀ j, eval p (P j) = 0 ∨ 2*t < |eval p (P j)|) :
    signRisk P decode p k t ≤ 2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (k:ℝ) * ε^2) :=
  SnpOracleNoise.sign_sample_bound P decode p hp k hk t ε ht he small gap
end

section
theorem eventually_guarded {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω] [Finite I]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (hp : isLaw p) :
    ∀ᶠ r : ℕ in atTop, signRisk P decode p (r^6) (1/(r:ℝ)) ≤
      2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (r:ℝ)^2) :=
  SnpOracleNoise.eventually_guarded P decode p hp
end

section
theorem consistent_decision {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω] [Finite I]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (hp : isLaw p) :
    Tendsto (fun r : ℕ => signRisk P decode p (r^6) (1/(r:ℝ))) atTop (nhds 0) :=
  SnpOracleNoise.consistent_decision P decode p hp
end

section
theorem no_positive_cap (eta : ℝ) (he : 0 < eta) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      admissibleOracle eta (resetFalse false t) ∧
      admissibleOracle eta (resetFalse true t) ∧
      ∀ (k : ℕ) (test : (Fin k → Observation) → Bool → ℝ), randomizedTest test →
        1/2 ≤ max (testError false (observedMass false t 0 (resetFalse false t)) test)
          (testError true (observedMass true t 0 (resetFalse true t)) test) :=
  SnpOracleNoise.no_positive_cap eta he
end

section
theorem finite_branch_risk (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
        ∀ (k : ℕ) (test : (Fin k → Observation) → Bool → ℝ), randomizedTest test →
          (1 - (1 - (1-tau)^2) * (3/8) * lambda^2 * (3-lambda^2))^k / 2 ≤
            max (testError false (observedMass false tau lambda f) test)
              (testError true (observedMass true tau lambda g) test) :=
  SnpOracleNoise.finite_branch_risk tau eta ht ht' he₁ he
end

end SnpOracleNoiseChallenge
