module

public import ContinuousLikelihood.Main

@[expose] public noncomputable section

open ContinuousLikelihood

namespace ContinuousLikelihoodChallenge

theorem linked_split {n : ℕ} (T : Sides n) (A : Side n) (E F : Link n)
    (hT : compatible T) (hi : internal A) (hE : linked A E) (hF : linked Aᶜ F)
    (hall : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, a ≠ b → c ≠ d →
      E a b → F c d → displays T a b c d) :
    A ∈ T := by
  exact @ContinuousLikelihood.linked_split n T A E F hT hi hE hF hall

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

theorem mixture_obstruction {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p v : Law Ω) (M : Set (Law Ω)) (z a W : ℝ) (hk : 0 < k)
    (hp : ProbabilityLaw p) (hv : ProbabilityLaw v) (hpos : ∀ y, 0 < p y)
    (hz : 0 ≤ z) (hz' : z < 1) (ha : 0 ≤ a)
    (hsize : 8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * (a * z) ^ 2)
    (hm : ∀ r ∈ M, ProbabilityLaw r ∧
      a * z ≤ tv (fun y => (1 - z) * p y + z * v y) r) :
    Real.exp (-(k * z ^ 2 * ∑ y, (v y - p y) ^ 2 / p y)) / 4 ≤
      independentMass (k := k) p {x | Real.exp W * score M x <
        likelihood (fun y => (1 - z) * p y + z * v y) x} := by
  exact @ContinuousLikelihood.mixture_obstruction Ω _ _ k p v M z a W hk hp hv hpos hz hz' ha hsize hm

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

theorem representative {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : A.ncard < 2 ^ (d + 1)) :
    ∃ i ∈ A, v * l ^ d ≤ w i := by
  exact @ContinuousLikelihood.representative n r p v l A w hc hv hl h1 d hd

theorem clade_links {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : n < 2 ^ (d + 1)) :
    linked A (closePair p (v * l ^ (d + 1)) w) := by
  exact @ContinuousLikelihood.clade_links n r p v l A w hc hv hl h1 d hd

theorem edge_links {n r : ℕ} (p : Law (Pattern n r)) (v l u : ℝ)
    (A : Side n) (w z : Fin n → ℝ) (ha : Clade p v l A w) (hb : Clade p v l Aᶜ z)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (hu : 0 ≤ u)
    (d : ℕ) (hd : n < 2 ^ (d + 1))
    (hcut : ∀ i ∈ A, ∀ j ∈ Aᶜ, mag p i j ≤ u * (w i * z j)) :
    shortPairs p (v * l ^ (d + 1)) u A := by
  exact @ContinuousLikelihood.edge_links n r p v l u A w z ha hb hv hl h1 hu d hd hcut

theorem protected_edges {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (v l u U : ℝ) (h : ℕ) (hn : n < 2 ^ (h + 1))
    (hp : ProbabilityLaw p) (hv : 0 < v) (hl : 0 < l) (hl1 : l ≤ 1)
    (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ ∃ w z, Clade p v l A w ∧ Clade p v l Aᶜ z ∧
      ∀ a ∈ A, ∀ b ∈ Aᶜ, mag p a b ≤ u * (w a * z b))
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t x, stochastic x → quartetLaw (T t) (output (d t) x))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ x, stochastic x ∧ q = output (d t) x)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap (v * l ^ (h + 1)) u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  exact @ContinuousLikelihood.protected_edges ι _ n j r k p d T L t₀ R v l u U h hn hp hv hl hl1 hu hu1 hR hT hQ hfit htrue hk h1 haU hd hδ hkU

theorem fixed_size_fit {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (M : Set (Law Ω)) (W : ℝ) (hk : 0 < k) (hW : 0 < W)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hm : ∀ z ∈ M, ProbabilityLaw z)
    (hne : M.Nonempty) :
    independentMass (k := k) q {x | Real.exp W * likelihood q x < score M x} ≤
      2 * (Fintype.card Ω : ℝ) / W := by
  exact @ContinuousLikelihood.fixed_size_fit Ω _ _ k q M W hk hW hq hpos hm hne

end ContinuousLikelihoodChallenge
