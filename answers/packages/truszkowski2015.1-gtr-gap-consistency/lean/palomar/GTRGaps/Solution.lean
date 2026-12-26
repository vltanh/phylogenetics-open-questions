import GTRGaps.Main

open scoped BigOperators

namespace GTRGapsChallenge

attribute [local instance] Classical.propDecidable

def IsProbability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def IsPositiveProbability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 < p a) ∧ ∑ a, p a = 1

noncomputable def divergence {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, p a * (Real.log (p a) - Real.log (q a))

noncomputable def score {C : Type*} [Fintype C] {A : C → Type*}
    [∀ c, Fintype (A c)] (k : C → ℝ) (r p : ∀ c, A c → ℝ) : ℝ :=
  ∑ c, k c * ∑ a, r c a * Real.log (p c a)

noncomputable def regret {C : Type*} [Fintype C] {A : C → Type*}
    [∀ c, Fintype (A c)] (k : C → ℝ) (r p : ∀ c, A c → ℝ) : ℝ :=
  ∑ c, k c * divergence (r c) (p c)

noncomputable def mean {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * X ω

noncomputable def histogram {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] (sample : I → A) (a : A) : ℝ :=
  (∑ i, if sample i = a then (1 : ℝ) else 0) / Fintype.card I

noncomputable def spectral {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) (a : A → ℝ) : Matrix A A ℝ :=
  U * Matrix.diagonal a * U.transpose

noncomputable def spectralExp {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) (a : A → ℝ) : Matrix A A ℝ :=
  spectral U (fun i ↦ Real.exp (a i))

def Orthonormal {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) : Prop := U.transpose * U = 1 ∧ U * U.transpose = 1

noncomputable def weightedTrace {A : Type*} [Fintype A]
    (π : A → ℝ) (S : Matrix A A ℝ) : ℝ := ∑ i, π i * S i i

noncomputable def symmetrize {A : Type*} (π : A → ℝ)
    (P : Matrix A A ℝ) : Matrix A A ℝ :=
  fun i j ↦ P i j / (Real.sqrt (π i) * Real.sqrt (π j))

noncomputable def generator {A : Type*} (π : A → ℝ)
    (S : Matrix A A ℝ) : Matrix A A ℝ :=
  fun i j ↦ S i j * Real.sqrt (π j) / Real.sqrt (π i)

noncomputable def l1 {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, |p a - q a|

noncomputable def pushforward {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a, if f a = b then p a else 0

noncomputable def productWeight {I A : Type*} [Fintype I]
    (p : A → ℝ) (x : I → A) : ℝ := ∏ i, p (x i)

theorem divergence_eq_score_difference
    {C : Type*} [Fintype C] {A : C → Type*} [∀ c, Fintype (A c)]
    (k : C → ℝ) (r p q : ∀ c, A c → ℝ) :
    regret k r q - regret k r p = score k r p - score k r q := by
  exact GTRGaps.divergence_eq_score_difference k r p q

theorem hellinger_le_divergence {A : Type*} [Fintype A]
    {p q : A → ℝ} (hp : IsProbability p) (hq : IsPositiveProbability q) :
    (∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2) ≤ divergence p q := by
  exact GTRGaps.hellinger_le_divergence hp hq

theorem l1_sq_le_four_divergence {A : Type*} [Fintype A]
    {p q : A → ℝ} (hp : IsProbability p) (hq : IsPositiveProbability q) :
    l1 p q ^ 2 ≤ 4 * divergence p q := by
  exact GTRGaps.l1_sq_le_four_divergence hp hq

theorem divergence_le_chisquare {A : Type*} [Fintype A]
    {r p : A → ℝ} (hr : IsProbability r) (hp : IsPositiveProbability p) :
    divergence r p ≤ ∑ a, (r a - p a) ^ 2 / p a := by
  exact GTRGaps.divergence_le_chisquare hr hp

theorem l1_pushforward_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (p q : A → ℝ) :
    l1 (pushforward f p) (pushforward f q) ≤ l1 p q := by
  exact GTRGaps.l1_pushforward_le f p q

theorem covered_marginal_likelihood_bound
    {C B : Type*} [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B]
    {A : C → Type*} [∀ c, Fintype (A c)]
    (I : Finset C) (f : ∀ c, A c → B)
    {k : C → ℝ} {r p q : ∀ c, A c → ℝ} {P Q : B → ℝ} {η : ℝ}
    (hk : ∀ c, 0 ≤ k c) (hr : ∀ c, IsProbability (r c))
    (hp : ∀ c, IsPositiveProbability (p c))
    (hq : ∀ c, IsPositiveProbability (q c))
    (hP : ∀ c ∈ I, pushforward (f c) (p c) = P)
    (hQ : ∀ c ∈ I, pushforward (f c) (q c) = Q)
    (hscore : score k r p - η ≤ score k r q) :
    (∑ c ∈ I, k c) * l1 P Q ^ 2 ≤ 16 * regret k r p + 8 * η := by
  exact GTRGaps.covered_marginal_likelihood_bound I f hk hr hp hq hP hQ hscore

theorem product_expectation {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] (p : A → ℝ) (h : I → A → ℝ) :
    mean (productWeight p) (fun x : I → A ↦ ∏ i, h i (x i)) =
      ∏ i, ∑ a, p a * h i a := by
  exact GTRGaps.product_expectation p h

theorem product_mass {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] {p : A → ℝ} (hp : IsProbability p) :
    IsProbability (productWeight (I := I) p) := by
  exact GTRGaps.product_mass (I := I) hp

theorem histogram_variance {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A]
    {p : A → ℝ} (hp : IsProbability p) (hn : 0 < Fintype.card I) (a : A) :
    mean (productWeight p) (fun x : I → A ↦ (histogram x a - p a) ^ 2) =
      p a * (1 - p a) / Fintype.card I := by
  exact GTRGaps.histogram_variance (I := I) hp hn a

theorem histogram_probability {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] (sample : I → A) (hn : 0 < Fintype.card I) :
    IsProbability (histogram sample) := by
  exact GTRGaps.histogram_probability sample hn

theorem histogram_score {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] (sample : I → A) (hn : 0 < Fintype.card I) (p : A → ℝ) :
    (Fintype.card I : ℝ) * (∑ a, histogram sample a * Real.log (p a)) =
      ∑ i, Real.log (p (sample i)) := by
  exact GTRGaps.histogram_score sample hn p

theorem expected_saturated_regret {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A]
    {p : A → ℝ} (hp : IsPositiveProbability p) (hn : 0 < Fintype.card I) :
    mean (productWeight p) (fun sample : I → A ↦
      (Fintype.card I : ℝ) * divergence (histogram sample) p) ≤
      (Fintype.card A : ℝ) - 1 := by
  exact GTRGaps.expected_saturated_regret (I := I) hp hn

theorem expected_category_regret
    {Ω C : Type*} [Fintype Ω] [Fintype C]
    {A : C → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
    (n : C → ℕ) (sample : Ω → ∀ c, Fin (n c) → A c)
    {w : Ω → ℝ} {p : ∀ c, A c → ℝ}
    (hp : ∀ c, IsPositiveProbability (p c)) (hn : ∀ c, 0 < n c)
    (hlaw : ∀ c, pushforward (fun ω ↦ sample ω c) w = productWeight (p c)) :
    mean w (fun ω ↦ regret (fun c ↦ (n c : ℝ))
      (fun c ↦ histogram (sample ω c)) p) ≤
      ∑ c, ((Fintype.card (A c) : ℝ) - 1) := by
  exact GTRGaps.expected_category_regret n sample hp hn hlaw

theorem simultaneous_marginal_risk
    {Ω C J B : Type*} [Fintype Ω] [Fintype C] [Fintype J] [Fintype B]
    [DecidableEq C] [DecidableEq B]
    {A : C → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
    (n : C → ℕ) (sample : Ω → ∀ c, Fin (n c) → A c)
    (I : J → Finset C) (f : ∀ j c, A c → B)
    {w : Ω → ℝ} {p : ∀ c, A c → ℝ} {q : Ω → ∀ c, A c → ℝ}
    {P : J → B → ℝ} {Q : Ω → J → B → ℝ} {η K ε : ℝ}
    (hw : IsProbability w) (hp : ∀ c, IsPositiveProbability (p c))
    (hq : ∀ ω c, IsPositiveProbability (q ω c))
    (hn : ∀ c, 0 < n c) (hη : 0 ≤ η) (hε : 0 < ε)
    (hK : 0 < K) (hcov : ∀ j, K ≤ ∑ c ∈ I j, (n c : ℝ))
    (hlaw : ∀ c, pushforward (fun ω ↦ sample ω c) w = productWeight (p c))
    (hP : ∀ j c, c ∈ I j → pushforward (f j c) (p c) = P j)
    (hQ : ∀ ω j c, c ∈ I j → pushforward (f j c) (q ω c) = Q ω j)
    (hscore : ∀ ω, score (fun c ↦ (n c : ℝ))
      (fun c ↦ histogram (sample ω c)) p - η ≤
      score (fun c ↦ (n c : ℝ)) (fun c ↦ histogram (sample ω c)) (q ω)) :
    (K * ε ^ 2) * (∑ ω, if (∃ j, ε < l1 (P j) (Q ω j)) then w ω else 0) ≤
      16 * (∑ c, ((Fintype.card (A c) : ℝ) - 1)) + 8 * η := by
  exact GTRGaps.simultaneous_marginal_risk n sample I f hw hp hq hn hη hε hK hcov hlaw hP hQ hscore

theorem risk_tends_to_zero {K η R : ℕ → ℝ} {D ε : ℝ}
    (hK : ∀ n, 0 < K n) (hR : ∀ n, 0 ≤ R n) (hε : 0 < ε)
    (hbound : ∀ n, (K n * ε ^ 2) * R n ≤ 16 * D + 8 * η n)
    (hKlim : Filter.Tendsto K Filter.atTop Filter.atTop)
    (hηlim : Filter.Tendsto (fun n ↦ η n / K n) Filter.atTop (nhds 0)) :
    Filter.Tendsto R Filter.atTop (nhds 0) := by
  exact GTRGaps.risk_tends_to_zero hK hR hε hbound hKlim hηlim

theorem spectral_exp_injective {A : Type*} [Fintype A] [DecidableEq A]
    {U V : Matrix A A ℝ} {a b : A → ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (h : spectralExp U a = spectralExp V b) :
    spectral U a = spectral V b := by
  exact GTRGaps.spectral_exp_injective hU hV h

theorem normalized_spectral_scale_identifiable
    {A : Type*} [Fintype A] [DecidableEq A]
    {U V : Matrix A A ℝ} {a b π : A → ℝ} {t s : ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (hnU : weightedTrace π (spectral U a) = -1)
    (hnV : weightedTrace π (spectral V b) = -1)
    (ht : t ≠ 0)
    (h : spectralExp U (fun i ↦ t * a i) =
      spectralExp V (fun i ↦ s * b i)) :
    t = s ∧ spectral U a = spectral V b := by
  exact GTRGaps.normalized_spectral_scale_identifiable hU hV hnU hnV ht h

theorem joint_pair_identifiable
    {A : Type*} [Fintype A] [DecidableEq A]
    {P R U V : Matrix A A ℝ} {π ρ a b : A → ℝ} {t s : ℝ}
    (hU : Orthonormal U) (hV : Orthonormal V)
    (hrowP : ∀ i, ∑ j, P i j = π i)
    (hrowR : ∀ i, ∑ j, R i j = ρ i)
    (hrepP : symmetrize π P = spectralExp U (fun i ↦ t * a i))
    (hrepR : symmetrize ρ R = spectralExp V (fun i ↦ s * b i))
    (hnU : weightedTrace π (spectral U a) = -1)
    (hnV : weightedTrace ρ (spectral V b) = -1)
    (ht : t ≠ 0) (h : P = R) :
    π = ρ ∧ t = s ∧ generator π (spectral U a) = generator ρ (spectral V b) := by
  exact GTRGaps.joint_pair_identifiable hU hV hrowP hrowR hrepP hrepR hnU hnV ht h

theorem quartet_perturbation {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    ∃ a b c d e : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      a + c = 3 - δ ∧ b + d = 3 ∧ a + e + d = 3 ∧
      b + e + c = 3 ∧ c + e + d = 2 ∧ a + e + b = 4 := by
  exact GTRGaps.quartet_perturbation hd hu

theorem quartet_contrast {C : Type*} (i j k l : C) (p q : C → ℝ)
    {t : ℝ} (hp : 4 * t ≤ p i + p j - p k - p l)
    (hq : q i + q j = q k + q l) :
    ∃ c ∈ ({i, j, k, l} : Set C), t ≤ |p c - q c| := by
  exact GTRGaps.quartet_contrast i j k l p q hp hq

theorem separated_score {C : Type*} [Fintype C] {A : C → Type*} [∀ c, Fintype (A c)]
    (c : C) {k : C → ℝ} {r p q : ∀ c, A c → ℝ} {t η : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hr : ∀ i, IsProbability (r i))
    (hp : ∀ i, IsPositiveProbability (p i)) (hq : ∀ i, IsPositiveProbability (q i))
    (ht : 0 ≤ t) (hsep : t ≤ l1 (p c) (q c))
    (hsmall : 16 * regret k r p + 8 * η < k c * t ^ 2) :
    score k r q < score k r p - η := by
  exact GTRGaps.separated_score c hk hr hp hq ht hsep hsmall

theorem tilted_event {Ω : Type*} [Fintype Ω] (s : Finset Ω)
    (p q : Ω → ℝ) (hp : ∀ x, 0 < p x) (hq : (1 : ℝ) / 2 ≤ ∑ x ∈ s, q x) :
    1 ≤ 4 * (∑ x ∈ s, p x) * ∑ x, (q x) ^ 2 / p x := by
  exact GTRGaps.tilted_event s p q hp hq

end GTRGapsChallenge
