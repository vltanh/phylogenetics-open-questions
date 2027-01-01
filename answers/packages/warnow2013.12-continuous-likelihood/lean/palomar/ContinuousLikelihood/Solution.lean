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

theorem local_alternative {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p q : Law Ω) (M : Set (Law Ω)) (C W : ℝ) (hk : 0 < k)
    (hp : ∀ y, 0 < p y) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (hm : ∀ z ∈ M, ProbabilityLaw z ∧
      8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * tv q z ^ 2) :
    Real.exp (-C) / 4 ≤ independentMass (k := k) p
      {x | Real.exp W * score M x < likelihood q x} := by
  exact @ContinuousLikelihood.local_alternative Ω _ _ k p q M C W hk hp hq hpos hchi hm

theorem polynomial_budget (a j r k : ℕ) (δ U : ℝ) (ha : 0 < a) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log a ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * δ ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget a j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    W / k + scale j r k ≤ δ ^ 2 / 2 ∧
      N * (Real.exp (-(k : ℝ) * δ ^ 2 / 4) + Real.exp (k * scale j r k - W)) ≤ 2 / k := by
  exact @ContinuousLikelihood.polynomial_budget a j r k δ U ha hk h1 haU hd hδ hkU

theorem polynomial_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u U : ℝ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap s u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  exact @ContinuousLikelihood.polynomial_consensus ι _ n j r k p d T L t₀ R s u U hp hs hu hu1 hR hT hQ hfit htrue hk h1 haU hd hδ hkU

end ContinuousLikelihoodChallenge
