module

public import ContinuousLikelihood.Main

@[expose] public noncomputable section

open ContinuousLikelihood

namespace ContinuousLikelihoodChallenge

theorem rounded_row_dominates (r m : ℕ) (hm : 0 < m) (p : Law (Fin r))
    (hp : ProbabilityLaw p) :
    ProbabilityLaw (roundRow m p) ∧
      ∀ i, p i ≤ (1 + (r : ℝ) / m) * roundRow m p i := by
  exact @ContinuousLikelihood.rounded_row_dominates r m hm p hp

theorem likelihood_factors_dominate {H : Type*} [Fintype H] {k : ℕ}
    (f g : H → Fin k → ℝ) (c : ℝ) (positive : ∀ h i, 0 ≤ f h i)
    (dom : ∀ h i, f h i ≤ c * g h i) :
    (∑ h, ∏ i, f h i) ≤ c ^ k * ∑ h, ∏ i, g h i := by
  exact @ContinuousLikelihood.likelihood_factors_dominate H _ k f g c positive dom

theorem affinity_deficit {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ 1 + (-tv p q ^ 2 / 2) := by
  exact @ContinuousLikelihood.affinity_deficit Ω _ p q hp hq

theorem affinity_upper_bound {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ Real.exp (-tv p q ^ 2 / 2) := by
  exact @ContinuousLikelihood.affinity_upper_bound Ω _ p q hp hq

theorem probability_determinant_lipschitz (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ)
    (hA : ProbabilityMatrix A) (hB : ProbabilityMatrix B) :
    |A.det - B.det| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  exact @ContinuousLikelihood.probability_determinant_lipschitz r A B hA hB

theorem continuous_likelihood_supremum_union_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (wrong : Set (Law Ω)) (grid : Finset (Law Ω))
    (δ b c : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hwrong : ∀ q ∈ wrong, ProbabilityLaw q)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (hcover : Envelope c wrong grid) (hpenalty : b + c ≤ δ ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p wrong b) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  exact @ContinuousLikelihood.continuous_likelihood_supremum_union_bound Ω _ k p wrong grid δ b c hp hδ hwrong hgrid hcover hpenalty

theorem linked_split {n : ℕ} (T : Sides n) (A : Side n) (E F : Link n)
    (hT : compatible T) (hi : internal A) (hE : linked A E) (hF : linked Aᶜ F)
    (hall : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, a ≠ b → c ≠ d →
      E a b → F c d → displays T a b c d) :
    A ∈ T := by
  exact @ContinuousLikelihood.linked_split n T A E F hT hi hE hF hall

theorem pair_perturbation {n r : ℕ} (p q : Law (Pattern n r))
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (a b : Fin n) :
    |mag p a b - mag q a b| ≤ 2 * tv p q := by
  exact @ContinuousLikelihood.pair_perturbation n r p q hp hq a b

theorem cross_identity {n r : ℕ} (q : Law (Pattern n r)) (a b c d : Fin n)
    (hc : crosses q a b c d) :
    mag q a b * mag q c d = mag q a d * mag q c b := by
  exact @ContinuousLikelihood.cross_identity n r q a b c d hc

theorem quartet_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (a b c d : Fin n) (ht : arms p s u a b c d)
    (hqf : crosses q a b c d ∨ crosses q a b d c) :
    gap s u ≤ tv p q := by
  exact @ContinuousLikelihood.quartet_separation n r p q s u hp hq hs hu hu1 a b c d ht hqf

theorem output_probability {Ω : Type} [Fintype Ω] [DecidableEq Ω] {j r : ℕ}
    (d : Draws j r → Ω) (u : Rows j r) (hu : stochastic u) :
    ProbabilityLaw (output d u) := by
  exact @ContinuousLikelihood.output_probability Ω _ _ j r d u hu

theorem grid_envelope {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] {j r : ℕ}
    (d : ι → Draws j r → Ω) (bad : ι → Prop) (m : ℕ) (hm : 0 < m) :
    ∃ G : Finset (Law Ω), (∀ q ∈ G, q ∈ family d bad) ∧
      G.card ≤ budget (Fintype.card ι) j r m ∧ Envelope (scale j r m) (family d bad) G := by
  exact @ContinuousLikelihood.grid_envelope Ω ι _ _ _ j r d bad m hm

theorem split_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ) (A : Side n)
    (T : Sides n) (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hi : internal A) (hw : shortPairs p s u A)
    (hT : compatible T) (hQ : quartetLaw T q) (hmiss : A ∉ T) : gap s u ≤ tv p q := by
  exact @ContinuousLikelihood.split_separation n r p q s u A T hp hq hs hu hu1 hi hw hT hQ hmiss

theorem upper_tail {Ω : Type} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (M : Set (Law Ω)) (G : Finset (Law Ω)) (c W : ℝ)
    (hm : ∀ q ∈ M, ProbabilityLaw q)
    (hg : ∀ q ∈ G, ProbabilityLaw q) (hc : Envelope c M G) :
    independentMass (k := k) p {x | Real.exp W * likelihood p x < score M x} ≤
      (G.card : ℝ) * Real.exp (k * c - W) := by
  exact @ContinuousLikelihood.upper_tail Ω _ k p M G c W hm hg hc

theorem continuous_recovery {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (R : Sides n) (s u b : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hm : 0 < m) (hb : b + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p (family d (fun t => ¬ R ⊆ T t)) b) ≤
      (budget (Fintype.card ι) j r m : ℝ) * Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) := by
  exact @ContinuousLikelihood.continuous_recovery ι _ n j r k p d T R s u b m hp hs hu hu1 hR hT hQ hm hb

theorem reliable_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u W : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hm : 0 < m) (hk : 0 < k)
    (hW : W / k + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass p (failure L T t₀ R W k) ≤
      (budget (Fintype.card ι) j r m : ℝ) *
        (Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) + Real.exp (k * scale j r m - W)) := by
  exact @ContinuousLikelihood.reliable_consensus ι _ n j r k p d T L t₀ R s u W m hp hs hu hu1 hR hT hQ hfit htrue hm hk hW

theorem residual_mass {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q : Law Ω)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hk : 0 < k) :
    1 / 2 ≤ independentMass (k := k) q
      {x | residual q x ≤ 2 * k * (Fintype.card Ω : ℝ)} := by
  exact @ContinuousLikelihood.residual_mass Ω _ _ k q hq hpos hk

theorem residual_ratio {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q z : Law Ω)
    (hq : ProbabilityLaw q) (hz : ProbabilityLaw z) (hpos : ∀ y, 0 < q y)
    (hk : 0 < k) (x : Fin k → Ω) :
    likelihood z x ≤ Real.exp (2 * residual q x / k - k * tv q z ^ 2 / 2) * likelihood q x := by
  exact @ContinuousLikelihood.residual_ratio Ω _ _ k q z hq hz hpos hk x

theorem transfer_event {Ω : Type} [Fintype Ω] {k : ℕ} (p q : Law Ω)
    (hp : ∀ y, 0 < p y) (C : ℝ) (hk : 0 < k)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (E : Set (Fin k → Ω)) (he : 1 / 2 ≤ independentMass q E) :
    Real.exp (-C) / 4 ≤ independentMass p E := by
  exact @ContinuousLikelihood.transfer_event Ω _ k p q hp C hk hchi E he

theorem local_alternative {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p q : Law Ω) (M : Set (Law Ω)) (C W : ℝ) (hk : 0 < k)
    (hp : ∀ y, 0 < p y) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (hm : ∀ z ∈ M, ProbabilityLaw z ∧
      8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * tv q z ^ 2) :
    Real.exp (-C) / 4 ≤ independentMass (k := k) p
      {x | Real.exp W * score M x < likelihood q x} := by
  exact @ContinuousLikelihood.local_alternative Ω _ _ k p q M C W hk hp hq hpos hchi hm

end ContinuousLikelihoodChallenge
