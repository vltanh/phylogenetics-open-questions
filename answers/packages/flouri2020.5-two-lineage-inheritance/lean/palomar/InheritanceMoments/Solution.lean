module

public import InheritanceMoments.Main
public import InheritanceMoments.Population
public import InheritanceMoments.Tree
public import InheritanceMoments.Beta
public import InheritanceMoments.Bounds
public import InheritanceMoments.Design

@[expose] public section
namespace InheritanceMomentsChallenge
open MeasureTheory ProbabilityTheory InheritanceMoments
open InheritanceMoments.PulseHistory

theorem integrable_continuous (μ : Law) (f : unitInterval → ℝ) (hf : Continuous f) :
    Integrable f (μ : Measure unitInterval) := by
  exact InheritanceMoments.integrable_continuous μ f hf

theorem moment_zero (μ : Law) : moment μ 0 = 1 := by
  exact InheritanceMoments.moment_zero μ

theorem mixedMoment_zero_right (μ : Law) (a : ℕ) :
    mixedMoment μ a 0 = moment μ a := by
  exact InheritanceMoments.mixedMoment_zero_right μ a

theorem mixedMoment_step (μ : Law) (a b : ℕ) :
    mixedMoment μ a b = mixedMoment μ (a + 1) b + mixedMoment μ a (b + 1) := by
  exact InheritanceMoments.mixedMoment_step μ a b

theorem mixedMoment_eq_of_sameMoments {μ ν : Law} {n : ℕ} (h : SameMoments μ ν n)
    (a b : ℕ) (hab : a + b ≤ n) : mixedMoment μ a b = mixedMoment ν a b := by
  exact InheritanceMoments.mixedMoment_eq_of_sameMoments h a b hab

theorem sameMoments_of_exact_mixed {μ ν : Law} (n : ℕ)
    (h : ∀ a b, a + b = n → mixedMoment μ a b = mixedMoment ν a b) :
    SameMoments μ ν n := by
  exact InheritanceMoments.sameMoments_of_exact_mixed n h

theorem countMass_eq (μ : Law) (n k : ℕ) :
    countMass μ n k = (n.choose k : ℝ) * mixedMoment μ k (n - k) := by
  exact InheritanceMoments.countMass_eq μ n k

theorem counts_iff_moments (μ ν : Law) (n : ℕ) :
    SameCounts μ ν n ↔ SameMoments μ ν n := by
  exact InheritanceMoments.counts_iff_moments μ ν n

theorem countProbability_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ countProbability n k p := by
  exact InheritanceMoments.countProbability_nonneg n k hp hp1

theorem countProbability_total (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), countProbability n k p = 1 := by
  exact InheritanceMoments.countProbability_total n p

theorem countMass_nonneg (μ : Law) (n k : ℕ) : 0 ≤ countMass μ n k := by
  exact InheritanceMoments.countMass_nonneg μ n k

theorem countMass_total (μ : Law) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), countMass μ n k = 1 := by
  exact InheritanceMoments.countMass_total μ n

theorem flag_size {k : ℕ} (σ : Flags k) : leftFlags σ + rightFlags σ = k := by
  exact InheritanceMoments.flag_size σ

theorem flag_probability {k : ℕ} (σ : Flags k) (p : ℝ) :
    ∏ i, (if σ i then p else 1-p) = p ^ leftFlags σ * (1-p) ^ rightFlags σ := by
  exact InheritanceMoments.flag_probability σ p

theorem flag_total (k : ℕ) (p : ℝ) :
    ∑ σ : Flags k, p ^ leftFlags σ * (1-p) ^ rightFlags σ = 1 := by
  exact InheritanceMoments.flag_total k p

theorem flag_average (μ : Law) (k : ℕ) :
    ∑ σ : Flags k, mixedMoment μ (leftFlags σ) (rightFlags σ) = 1 := by
  exact InheritanceMoments.flag_average μ k

theorem routingAverage_eq {S : Type*} [Fintype S] (μ : Law)
    (left right : S → ℕ) (coefficient : S → ℝ) :
    routingAverage μ left right coefficient =
      ∑ s, coefficient s * mixedMoment μ (left s) (right s) := by
  exact InheritanceMoments.routingAverage_eq μ left right coefficient

theorem routingAverage_eq_of_sameMoments {S : Type*} [Fintype S] {μ ν : Law} {n : ℕ}
    (h : SameMoments μ ν n) (left right : S → ℕ) (coefficient : S → ℝ)
    (hcap : ∀ s, left s + right s ≤ n) :
    routingAverage μ left right coefficient = routingAverage ν left right coefficient := by
  exact InheritanceMoments.routingAverage_eq_of_sameMoments h left right coefficient hcap

theorem genealogyAverage_eq {G : Type*} [MeasurableSpace G] (μ : Law)
    (ρ : Measure G) [SFinite ρ] (left right : G → ℕ) (coefficient : G → ℝ)
    (hi : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((μ : Measure unitInterval).prod ρ)) :
    genealogyAverage μ ρ left right coefficient =
      ∫ g, coefficient g * mixedMoment μ (left g) (right g) ∂ρ := by
  exact InheritanceMoments.genealogyAverage_eq μ ρ left right coefficient hi

theorem genealogyAverage_eq_of_sameMoments {G : Type*} [MeasurableSpace G]
    {μ ν : Law} {n : ℕ} (h : SameMoments μ ν n) (ρ : Measure G) [SFinite ρ]
    (left right : G → ℕ) (coefficient : G → ℝ)
    (hcap : ∀ g, left g + right g ≤ n)
    (hμ : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((μ : Measure unitInterval).prod ρ))
    (hν : Integrable (Function.uncurry (genealogyDensity left right coefficient))
      ((ν : Measure unitInterval).prod ρ)) :
    genealogyAverage μ ρ left right coefficient =
      genealogyAverage ν ρ left right coefficient := by
  exact InheritanceMoments.genealogyAverage_eq_of_sameMoments h ρ left right coefficient hcap hμ hν

theorem monomial_nonneg {I : Type*} [Fintype I] (a b : I → ℕ)
    (p : I → unitInterval) : 0 ≤ monomial a b p := by
  exact InheritanceMoments.monomial_nonneg a b p

theorem monomial_add {I : Type*} [Fintype I] (a b x y : I → ℕ)
    (p : I → unitInterval) :
    monomial a b p * monomial x y p = monomial (a+x) (b+y) p := by
  exact InheritanceMoments.monomial_add a b x y p

theorem monomial_continuous {I : Type*} [Fintype I] (a b : I → ℕ) :
    Continuous (monomial a b) := by
  exact InheritanceMoments.monomial_continuous a b

theorem monomial_integrable {I : Type*} [Fintype I] (μ : JointLaw I)
    (a b : I → ℕ) : Integrable (monomial a b) (μ : Measure (I → unitInterval)) := by
  exact InheritanceMoments.monomial_integrable μ a b

theorem joint_nonneg {I : Type*} [Fintype I] (μ : JointLaw I) (a b : I → ℕ) :
    0 ≤ jointMoment μ a b := by
  exact InheritanceMoments.joint_nonneg μ a b

theorem joint_independent {I : Type*} [Fintype I] (μ : I → Law) (a b : I → ℕ) :
    jointMoment (independentLaw μ) a b = ∏ i, mixedMoment (μ i) (a i) (b i) := by
  exact InheritanceMoments.joint_independent μ a b

theorem average_expansion {I S : Type*} [Fintype I] [Fintype S] (μ : JointLaw I)
    (a b : S → I → ℕ) (c u : S → ℝ) (j : I → ℕ) :
    averaged μ a b c u j =
      ∑ s, c s * Real.exp (-u s) * jointMoment μ (a s + j) (b s) := by
  exact InheritanceMoments.average_expansion μ a b c u j

theorem product_expansion {I S : Type*} [Fintype I] [Fintype S]
    (μ : I → Law) (a b : S → I → ℕ) (c u : S → ℝ) (j : I → ℕ) :
    averaged (independentLaw μ) a b c u j =
      ∑ s, c s * Real.exp (-u s) * ∏ i, mixedMoment (μ i) (a s i + j i) (b s i) := by
  exact InheritanceMoments.product_expansion μ a b c u j

theorem independent_equivalence {I S : Type*} [Fintype I] [Fintype S]
    (μ ν : I → Law) (a b : S → I → ℕ) (c u : S → ℝ) (n j : I → ℕ)
    (h : ∀ i, SameMoments (μ i) (ν i) (n i))
    (hcap : ∀ s i, a s i + j i + b s i ≤ n i) :
    averaged (independentLaw μ) a b c u j = averaged (independentLaw ν) a b c u j := by
  exact InheritanceMoments.independent_equivalence μ ν a b c u n j h hcap

theorem beta_density (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (x : ℝ) :
    (betaPDF α β x).toReal = betaPDFReal α β x := by
  exact InheritanceMoments.beta_density α β ha hb x

theorem beta_integral (α β : ℝ) (ha : 0 < α) (hb : 0 < β)
    (f : ℝ → ℝ) : (∫ x, f x ∂betaMeasure α β) = ∫ x, betaPDFReal α β x * f x := by
  exact InheritanceMoments.beta_integral α β ha hb f

theorem beta_shift (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (a b : ℕ) (x : ℝ) :
    betaPDFReal α β x * ((clampP x : ℝ) ^ a * (1 - (clampP x : ℝ)) ^ b) =
      betaRatio α β a b * betaPDFReal (α+a) (β+b) x := by
  exact InheritanceMoments.beta_shift α β ha hb a b x

theorem beta_mixed (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (a b : ℕ) :
    mixedMoment (betaLaw α β ha hb) a b = betaRatio α β a b := by
  exact InheritanceMoments.beta_mixed α β ha hb a b

theorem beta_left (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    beta (α+1) β = beta α β * (α / (α+β)) := by
  exact InheritanceMoments.beta_left α β ha hb

theorem beta_right (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    beta α (β+1) = beta α β * (β / (α+β)) := by
  exact InheritanceMoments.beta_right α β ha hb

theorem beta_recurrence (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (a b : ℕ) :
    betaRatio α β 0 0 = 1 ∧
    betaRatio α β (a+1) b = betaRatio α β a b * ((α+a) / (α+β+a+b)) ∧
    betaRatio α β a (b+1) = betaRatio α β a b * ((β+b) / (α+β+a+b)) := by
  exact InheritanceMoments.beta_recurrence α β ha hb a b

theorem fixed_mixed (x : unitInterval) (a b : ℕ) :
    mixedMoment (fixedLaw x) a b = (x : ℝ)^a * (1 - (x : ℝ))^b := by
  exact InheritanceMoments.fixed_mixed x a b

theorem mixture_probability {C I : Type*} [Fintype C] [Fintype I]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law) :
    IsProbabilityMeasure (mixture w μ) := by
  exact InheritanceMoments.mixture_probability hw ht μ

theorem mixture_moment {C I : Type*} [Fintype C] [Fintype I]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (μ : C → I → Law) (a b : I → ℕ) :
    (∫ p, monomial a b p ∂mixture w μ) =
      ∑ c, w c * ∏ i, mixedMoment (μ c i) (a i) (b i) := by
  exact InheritanceMoments.mixture_moment hw μ a b

theorem sign_product (a b x : Bool) : signBit a x * signBit b x = signBit (xor a b) x := by
  exact InheritanceMoments.sign_product a b x

theorem character_product (a b x : DNA) :
    character a x * character b x = character (combine a b) x := by
  exact InheritanceMoments.character_product a b x

theorem character_identity (x : DNA) : character neutral x = 1 := by
  exact InheritanceMoments.character_identity x

theorem character_sum (k : DNA) :
    ∑ x, character k x = if k = neutral then 4 else 0 := by
  exact InheritanceMoments.character_sum k

theorem character_orthogonal (x y : DNA) :
    ∑ k, character k x * character k y = if x = y then 4 else 0 := by
  exact InheritanceMoments.character_orthogonal x y

theorem substitution_split (t : ℝ) (x y : DNA) :
    substitution t x y = (1 - Real.exp (-t)) / 4 +
      if x = y then Real.exp (-t) else 0 := by
  exact InheritanceMoments.substitution_split t x y

theorem substitution_stochastic {t : ℝ} (ht : 0 ≤ t) (x : DNA) :
    (∀ y, 0 ≤ substitution t x y) ∧ (∑ y, substitution t x y) = 1 := by
  exact InheritanceMoments.substitution_stochastic ht x

theorem substitution_eigen (t : ℝ) (x k : DNA) :
    ∑ y, substitution t x y * character k y =
      Real.exp (-t * active k) * character k x := by
  exact InheritanceMoments.substitution_eigen t x k

theorem active_subadditive (a b : DNA) : active (combine a b) ≤ active a + active b := by
  exact InheritanceMoments.active_subadditive a b

theorem block_product {J : Type*} [Fintype J] (a b x : J → DNA) :
    pattern a x * pattern b x = pattern (fun i => combine (a i) (b i)) x := by
  exact InheritanceMoments.block_product a b x

theorem block_loss {J : Type*} [Fintype J] (a b : J → DNA) :
    activeSites (fun i => combine (a i) (b i)) ≤ activeSites a + activeSites b := by
  exact InheritanceMoments.block_loss a b

theorem block_eigen {J : Type*} [Fintype J] [DecidableEq J] (t : ℝ) (x k : J → DNA) :
    ∑ y : J → DNA, (∏ i, substitution t (x i) (y i)) * pattern k y =
      Real.exp (-t * activeSites k) * pattern k x := by
  exact InheritanceMoments.block_eigen t x k

theorem uniform_root {J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA) :
    (∑ x, pattern k x) = if ∀ i, k i = neutral then 4 ^ Fintype.card J else 0 := by
  exact InheritanceMoments.uniform_root k

theorem block_orthogonal {J : Type*} [Fintype J] [DecidableEq J] (x y : J → DNA) :
    ∑ k, pattern k x * pattern k y = if x = y then 4 ^ Fintype.card J else 0 := by
  exact InheritanceMoments.block_orthogonal x y

theorem inversion {J : Type*} [Fintype J] [DecidableEq J]
    (P : (J → DNA) → ℝ) (x : J → DNA) :
    (∑ k, transform P k * pattern k x) / 4 ^ Fintype.card J = P x := by
  exact InheritanceMoments.inversion P x

theorem root_character {J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA) :
    (∑ x, pattern k x) / 4 ^ Fintype.card J =
      if ∀ i, k i = neutral then 1 else 0 := by
  exact InheritanceMoments.root_character k

theorem forced_mode (x y : DNA) : combine x y = neutral ↔ y = x := by
  exact InheritanceMoments.forced_mode x y

theorem tree_eigen {J : Type*} [Fintype J] [DecidableEq J] (g : ModeTree J)
    (x : J → DNA) :
    treeMoment g x = Real.exp (-(treeCost g)) * pattern (cladeMode g) x := by
  exact InheritanceMoments.tree_eigen g x

theorem tree_character {J : Type*} [Fintype J] [DecidableEq J] (g : ModeTree J) :
    (∑ x, treeMoment g x) / 4 ^ Fintype.card J =
      if ∀ i, cladeMode g i = neutral then Real.exp (-(treeCost g)) else 0 := by
  exact InheritanceMoments.tree_character g

theorem profile_sum {I P : Type*} [Fintype I] [DecidableEq P]
    (tag : I → P) (w : I → ℝ) (v : P → ℝ) :
    ∑ i, w i * v (tag i) =
    ∑ p ∈ Finset.univ.image tag, (∑ i with tag i = p, w i) * v p := by
  exact InheritanceMoments.profile_sum tag w v

theorem profile_convolution {I J P : Type*} [Fintype I] [Fintype J] [Add P]
    [DecidableEq P] (a : I → P) (b : J → P) (u : I → ℝ) (w : J → ℝ) (v : P → ℝ) :
    ∑ i, ∑ j, (u i * w j) * v (a i + b j) =
    ∑ p ∈ Finset.univ.image a, ∑ q ∈ Finset.univ.image b,
      ((∑ i with a i = p, u i) * ∑ j with b j = q, w j) * v (p+q) := by
  exact InheritanceMoments.profile_convolution a b u w v

theorem one_merge_drop {r δ δ' z : ℝ} (hr : 0 < r) (hd : δ' ≤ δ) :
    z + δ' < r + z + δ := by
  exact InheritanceMoments.one_merge_drop hr hd

theorem merger_loss {J : Type*} [Fintype J] (a b : J → DNA) (j : ℕ)
    (z : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    r * (j+1 : ℝ) * j / 2 + z + d * activeSites (fun i => combine (a i) (b i)) <
      r * (j+2 : ℝ) * (j+1) / 2 + z + d * (activeSites a + activeSites b) := by
  exact InheritanceMoments.merger_loss a b j z hr hd

theorem wait_mode {L g : ℝ} (h : g < L) (a t : ℝ) :
    waitIntegral L t (fun x => a * Real.exp (-g*x)) =
      a * (Real.exp (-g*t) - Real.exp (-L*t)) / (L-g) := by
  exact InheritanceMoments.wait_mode h a t

theorem root_mode {L : ℝ} (h : 0 < L) (r a : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-L*u) * (r*a)) = r*a/L := by
  exact InheritanceMoments.root_mode h r a

theorem evaluate_append (x y : Modes) (t : ℝ) :
    evaluate (x ++ y) t = evaluate x t + evaluate y t := by
  exact InheritanceMoments.evaluate_append x y t

theorem evaluate_cons (g a : ℝ) (z : Modes) (t : ℝ) :
    evaluate ((g,a) :: z) t = a * Real.exp (-g*t) + evaluate z t := by
  exact InheritanceMoments.evaluate_cons g a z t

theorem evaluate_continuous (z : Modes) : Continuous (evaluate z) := by
  exact InheritanceMoments.evaluate_continuous z

theorem evaluate_flat {I : Type*} (l : List I) (f : I → Modes) (t : ℝ) :
    evaluate (l.flatMap f) t = (l.map fun i => evaluate (f i) t).sum := by
  exact InheritanceMoments.evaluate_flat l f t

theorem wait_add (L t : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    waitIntegral L t (fun x => f x + g x) = waitIntegral L t f + waitIntegral L t g := by
  exact InheritanceMoments.wait_add L t hf hg

theorem lift_modes (L r t : ℝ) (z : Modes) (hz : ∀ a ∈ z, a.1 < L) :
    evaluate (z.flatMap (liftMode L r)) t = r * waitIntegral L t (evaluate z) := by
  exact InheritanceMoments.lift_modes L r t z hz

theorem spectral_bound {S : Type*} (E : Epoch S) (h : descending E)
    (n : ℕ) (s : S) : ∀ a ∈ spectrum E n s, a.1 ≤ E.loss s := by
  exact InheritanceMoments.spectral_bound E h n s

theorem spectrum_exact {S : Type*} (E : Epoch S) (h : descending E)
    (n : ℕ) (s : S) (t : ℝ) :
    evaluate (spectrum E n s) t = firstMerger E n s t := by
  exact InheritanceMoments.spectrum_exact E h n s t

theorem atom_product {I : Type*} [Fintype I] (p : I → unitInterval) (a b : Atom I) :
    atomValue p (joinAtom a b) = atomValue p a * atomValue p b := by
  exact InheritanceMoments.atom_product p a b

theorem route_action {I S : Type*} [Fintype I] (p : I → unitInterval)
    (choices : S → List ((I → ℕ) × (I → ℕ) × S)) (v : S → ℝ) (s : S) :
    act p (routingLayer choices) v s =
      ((choices s).map fun e => monomial e.1 e.2.1 p * v e.2.2).sum := by
  exact InheritanceMoments.route_action p choices v s

theorem read_merge {S : Type*} (L r : ℝ) (v : S → ℝ) (a : Wave S) :
    (liftWave L r a).map (readWave v) = liftMode L r (readWave v a) := by
  exact InheritanceMoments.read_merge L r v a

theorem read_waves {S : Type*} (E : Epoch S) (v : S → ℝ) (n : ℕ) (s : S) :
    (waves E n s).map (readWave v) = spectrum {E with boundary := v} n s := by
  exact InheritanceMoments.read_waves E v n s

theorem time_action {I S : Type*} [Fintype I] (p : I → unitInterval) (E : Epoch S)
    (h : descending E) (n : ℕ) (t : ℝ) (v : S → ℝ) (s : S) :
    act p (timeLayer I E n t) v s = firstMerger {E with boundary := v} n s t := by
  exact InheritanceMoments.time_action p E h n t v s

theorem extend_value {I S : Type*} [Fintype I] (p : I → unitInterval)
    (out : S → List (Atom I)) (l : List (Atom I × S)) :
    ((l.flatMap fun a => (out a.2).map (joinAtom a.1)).map (atomValue p)).sum =
      (l.map fun a => atomValue p a.1 * ((out a.2).map (atomValue p)).sum).sum := by
  exact InheritanceMoments.extend_value p out l

theorem run_exact {I S : Type*} [Fintype I] (p : I → unitInterval)
    (ls : List (Layer I S)) (root : S → ℝ) (s : S) :
    ((compileLayers ls root s).map (atomValue p)).sum = runLayers p ls root s := by
  exact InheritanceMoments.run_exact p ls root s

theorem layer_expansion {I S : Type*} [Fintype I] (p : I → unitInterval)
    (ls : List (Layer I S)) (root : S → ℝ) (s : S) :
    let terms := compileLayers ls root s
    runLayers p ls root s = expansion (fun i => (terms.get i).left)
      (fun i => (terms.get i).right) (fun i => (terms.get i).coeff)
      (fun i => (terms.get i).exposure) p := by
  exact InheritanceMoments.layer_expansion p ls root s

theorem msci_average {I S : Type*} [Fintype I] (μ : JointLaw I)
    (ls : List (Layer I S)) (root : S → ℝ) (s : S) (j : I → ℕ) :
    let terms := compileLayers ls root s
    (∫ p, runLayers p ls root s * monomial j 0 p ∂(μ : Measure (I → unitInterval))) =
      ∑ i, (terms.get i).coeff * Real.exp (-(terms.get i).exposure) *
        jointMoment μ ((terms.get i).left + j) (terms.get i).right := by
  exact InheritanceMoments.msci_average μ ls root s j

theorem mixture_layers {C I S : Type*} [Fintype C] [Fintype I]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law)
    (ls : List (Layer I S)) (r : S → ℝ) (x : S) (j : I → ℕ) :
    (∫ p, runLayers p ls r x * monomial j 0 p ∂mixture w μ) =
      ((compileLayers ls r x).map (meanAtom w μ j)).sum := by
  exact InheritanceMoments.mixture_layers hw ht μ ls r x j

theorem layers_continuous {I S : Type*} [Fintype I] (ls : List (Layer I S))
    (r : S → ℝ) (x : S) :
    Continuous (fun p => runLayers p ls r x) := by
  exact InheritanceMoments.layers_continuous ls r x

theorem msci_dna {C I J S : Type*} [Fintype C] [Fintype I] [Fintype J] [DecidableEq J]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law)
    (ls : (J → DNA) → List (Layer I S)) (r : (J → DNA) → S → ℝ)
    (x : S) (P : (I → unitInterval) → (J → DNA) → ℝ)
    (h : ∀ p k, transform (P p) k = runLayers p (ls k) (r k) x)
    (y : J → DNA) (j : I → ℕ) :
    (∫ p, P p y * monomial j 0 p ∂mixture w μ) =
      (∑ k, ((compileLayers (ls k) (r k) x).map (meanAtom w μ j)).sum *
        pattern k y) / 4 ^ Fintype.card J := by
  exact InheritanceMoments.msci_dna hw ht μ ls r x P h y j

theorem folded_label (l : List DNA) (x : DNA) :
    character (l.foldr combine neutral) x = (l.map fun k => character k x).prod := by
  exact InheritanceMoments.folded_label l x

theorem grouped_label {J B : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k : J → DNA) (z : B → DNA) :
    pattern k (z ∘ ρ) = pattern (groupLabel ρ k) z := by
  exact InheritanceMoments.grouped_label ρ k z

theorem character_shift (x z k : DNA) :
    character k (combine x z) = character k x * character k z := by
  exact InheritanceMoments.character_shift x z k

theorem translate_character {J B : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k x : J → DNA) (z : B → DNA) :
    pattern k (shift ρ z x) = pattern k x * pattern (groupLabel ρ k) z := by
  exact InheritanceMoments.translate_character ρ k x z

theorem shift_involution {J B : Type*} (ρ : J → B) (z : B → DNA) :
    Function.Involutive (shift ρ z) := by
  exact InheritanceMoments.shift_involution ρ z

theorem substitution_increment (x y : DNA) (t : ℝ) :
    substitution t x y = substitution t neutral (combine x y) := by
  exact InheritanceMoments.substitution_increment x y t

theorem transform_shift {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k : J → DNA) (z : B → DNA) (v : ArrayDNA J) :
    transform (v ∘ shift ρ z) k = transform v k * pattern (groupLabel ρ k) z := by
  exact InheritanceMoments.transform_shift ρ k z v

theorem branch_transform {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (r d t : ℝ) (v : ArrayDNA J) (k : J → DNA) :
    transform (branch ρ r d t v) k =
      Real.exp (-(r + d * activeSites (groupLabel ρ k))*t) * transform v k := by
  exact InheritanceMoments.branch_transform ρ r d t v k

theorem ancestral_transform {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k : J → DNA) :
    transform (ancestral ρ) k = if ∀ b, groupLabel ρ k b = neutral then 1 else 0 := by
  exact InheritanceMoments.ancestral_transform ρ k

theorem branch_at_mode {J B S : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (s : S) (u : ℝ) (v : ArrayDNA J) (k : J → DNA) :
    transform (branch (M.index s) (M.hazard s) M.decay u v) k =
      Real.exp (-(atMode M k).loss s*u) * transform v k := by
  exact InheritanceMoments.branch_at_mode M s u v k

theorem transform_add {J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA)
    (f g : ArrayDNA J) :
    transform (fun y => f y + g y) k = transform f k + transform g k := by
  exact InheritanceMoments.transform_add k f g

theorem transform_list {A J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA)
    (l : List A) (w : A → ℝ) (v : A → ArrayDNA J) :
    transform (fun y => (l.map fun e => w e * v e y).sum) k =
      (l.map fun e => w e * transform (v e) k).sum := by
  exact InheritanceMoments.transform_list k l w v

theorem transform_continuous_iff {J : Type*} [Fintype J] [DecidableEq J]
    (F : ℝ → ArrayDNA J) :
    (∀ k, Continuous (fun x => transform (F x) k)) ↔ ∀ y, Continuous (fun x => F x y) := by
  exact InheritanceMoments.transform_continuous_iff F

theorem transform_interval {J : Type*} [Fintype J] [DecidableEq J]
    (F : ℝ → ArrayDNA J) (h : ∀ k, Continuous (fun x => transform (F x) k))
    (k : J → DNA) (t : ℝ) :
    transform (fun y => ∫ x in (0:ℝ)..t, F x y) k =
      ∫ x in (0:ℝ)..t, transform (F x) k := by
  exact InheritanceMoments.transform_interval F h k t

theorem transform_integral {J : Type*} [Fintype J] [DecidableEq J]
    (F : ℝ → ArrayDNA J) (μ : Measure ℝ) (h : ∀ k, Integrable (fun x => transform (F x) k) μ)
    (k : J → DNA) :
    transform (fun y => ∫ x, F x y ∂μ) k =
      ∫ x, transform (F x) k ∂μ := by
  exact InheritanceMoments.transform_integral F μ h k

theorem positive_root {J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (hd : 0 ≤ M.decay)
    (hr : ∀ s, ¬(M.jumps s).isEmpty → 0 < M.hazard s) :
    positiveRoot M := by
  exact InheritanceMoments.positive_root M hd hr

theorem root_transform {J B S : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (h : positiveRoot M) (n : ℕ) (s : S) (k : J → DNA) :
    transform (rootDNA M n s) k = rootMode M k n s := by
  exact InheritanceMoments.root_transform M h n s k

theorem merger_continuous {S : Type*} (E : Epoch S) (h : descending E) (n : ℕ) (s : S) :
    Continuous (firstMerger E n s) := by
  exact InheritanceMoments.merger_continuous E h n s

theorem epoch_transform {J B S : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (h : ∀ k, descending (atMode M k)) (v : S → ArrayDNA J)
    (n : ℕ) (s : S) (t : ℝ) (k : J → DNA) :
    transform (epochDNA M v n s t) k =
      firstMerger {atMode M k with boundary := fun a => transform (v a) k} n s t := by
  exact InheritanceMoments.epoch_transform M h v n s t k

theorem stage_transform {I J B S : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (p : I → unitInterval) (g : Stage I J B S) (h : regularStage g)
    (v : S → ArrayDNA J) (s : S) (k : J → DNA) :
    transform (onDNA p g v s) k =
      act p (onMode k g) (fun a => transform (v a) k) s := by
  exact InheritanceMoments.stage_transform p g h v s k

theorem population_transform {I J B S : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (p : I → unitInterval) (ls : List (Stage I J B S)) (hl : ∀ g ∈ ls, regularStage g)
    (M : Population J B S) (hr : positiveRoot M) (n : ℕ) (s : S) (k : J → DNA) :
    transform (ls.foldr (onDNA p) (rootDNA M n) s) k =
      runLayers p (ls.map (onMode k)) (rootMode M k n) s := by
  exact InheritanceMoments.population_transform p ls hl M hr n s k

theorem msci_nucleotides {C I J B S : Type*}
    [Fintype C] [Fintype I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law)
    (ls : List (Stage I J B S)) (hl : ∀ g ∈ ls, regularStage g)
    (M : Population J B S) (hr : positiveRoot M) (n : ℕ) (s : S) (y : J → DNA)
    (j : I → ℕ) :
    (∫ p, ls.foldr (onDNA p) (rootDNA M n) s y * monomial j 0 p ∂mixture w μ) =
      (∑ k, ((compileLayers (ls.map (onMode k)) (rootMode M k n) s).map
        (meanAtom w μ j)).sum * pattern k y) / 4 ^ Fintype.card J := by
  exact InheritanceMoments.msci_nucleotides hw ht μ ls hl M hr n s y j

theorem posterior_total {M L : Type*} [Fintype M] [Fintype L]
    (prior : M → ℝ) (lik : M → L → ℝ) (he : 0 < evidence prior lik) :
    ∑ m, (prior m * ∏ i, lik m i) / evidence prior lik = 1 := by
  exact InheritanceMoments.posterior_total prior lik he

theorem outside_eq {M L : Type*} [Fintype L] [DecidableEq L]
    (prior : M → ℝ) (lik : M → L → ℝ) (m : M) (i : L) :
    outside prior lik m i * lik m i = prior m * ∏ j, lik m j := by
  exact InheritanceMoments.outside_eq prior lik m i

theorem posterior_moment {M L : Type*} [Fintype M] [Fintype L] [DecidableEq L]
    (prior : M → ℝ) (lik : M → L → ℝ) (weighted : M → ℝ) (i : L)
    (h : ∀ m, 0 < lik m i) :
    (∑ m, outside prior lik m i * weighted m) / evidence prior lik =
      ∑ m, ((prior m * ∏ j, lik m j) / evidence prior lik) * (weighted m / lik m i) := by
  exact InheritanceMoments.posterior_moment prior lik weighted i h

theorem taylor_enclosure {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hn : 0 < n) :
    Real.exp (-x) ∈ Set.Icc
      ((∑ m ∈ Finset.range n, (-x)^m / (m.factorial : ℝ)) -
        x^n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)))
      ((∑ m ∈ Finset.range n, (-x)^m / (m.factorial : ℝ)) +
        x^n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) := by
  exact InheritanceMoments.taylor_enclosure hx h1 hn

theorem outward_enclosure {l x h d : ℝ} (hd : 0 < d) (hmem : x ∈ Set.Icc l h) :
    x ∈ Set.Icc ((⌊l*d⌋ : ℝ)/d) (-((⌊-h*d⌋ : ℝ)/d)) := by
  exact InheritanceMoments.outward_enclosure hd hmem

theorem signed_enclosure {l x h : ℝ} (hmem : x ∈ Set.Icc l h) (c : ℝ) :
    c*x ∈ Set.Icc (min (c*l) (c*h)) (max (c*l) (c*h)) := by
  exact InheritanceMoments.signed_enclosure hmem c

theorem product_enclosure {a x b c y d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    x*y ∈ Set.Icc (a*c) (b*d) := by
  exact InheritanceMoments.product_enclosure ha hc hx hy

theorem double_enclosure {l x h : ℝ} (hl : 0 ≤ l) (hx : Real.exp (-x) ∈ Set.Icc l h) :
    Real.exp (-(2*x)) ∈ Set.Icc (l*l) (h*h) := by
  exact InheritanceMoments.double_enclosure hl hx

theorem quotient_enclosure {a x b c y d : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
    x/y ∈ Set.Icc (a/d) (b/c) := by
  exact InheritanceMoments.quotient_enclosure ha hc hx hy

theorem sum_enclosure {I : Type*} [Fintype I] {l x h : I → ℝ}
    (hm : ∀ i, x i ∈ Set.Icc (l i) (h i)) :
    ∑ i, x i ∈ Set.Icc (∑ i, l i) (∑ i, h i) := by
  exact InheritanceMoments.sum_enclosure hm

theorem variance_enclosure {a x b c y d : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) (hl : x^2 ≤ y) (hu : y ≤ x) :
    y - x^2 ∈ Set.Icc (max 0 (c - b^2)) (min (1/4) (d - a^2)) := by
  exact InheritanceMoments.variance_enclosure ha hx hy hl hu

theorem integral_quadratic (μ : Law) (a b d : ℝ) :
    (∫ p : unitInterval, a + b * (p : ℝ) + d * (p : ℝ) ^ 2
      ∂(μ : Measure unitInterval)) = a + b * moment μ 1 + d * moment μ 2 := by
  exact InheritanceMoments.integral_quadratic μ a b d

theorem moment_nonneg (μ : Law) (k : ℕ) : 0 ≤ moment μ k := by
  exact InheritanceMoments.moment_nonneg μ k

theorem mean_le_one (μ : Law) : moment μ 1 ≤ 1 := by
  exact InheritanceMoments.mean_le_one μ

theorem second_le_mean (μ : Law) : moment μ 2 ≤ moment μ 1 := by
  exact InheritanceMoments.second_le_mean μ

theorem variance_eq_integral (μ : Law) :
    variance μ = ∫ p : unitInterval, ((p : ℝ) - moment μ 1) ^ 2
      ∂(μ : Measure unitInterval) := by
  exact InheritanceMoments.variance_eq_integral μ

theorem variance_nonneg (μ : Law) : 0 ≤ variance μ := by
  exact InheritanceMoments.variance_nonneg μ

theorem mean_sq_le_second (μ : Law) : moment μ 1 ^ 2 ≤ moment μ 2 := by
  exact InheritanceMoments.mean_sq_le_second μ

theorem sum_history (f : PulseHistory → ℝ) :
    ∑ h, f h = f mergedLeft + f mergedRight + f leftLeft +
      f leftRight + f rightLeft + f rightRight := by
  exact InheritanceMoments.sum_history f

theorem historyWeight_total (c p : ℝ) : ∑ h, historyWeight c p h = 1 := by
  exact InheritanceMoments.historyWeight_total c p

theorem historyWeight_nonneg {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : PulseHistory) : 0 ≤ historyWeight c p h := by
  exact InheritanceMoments.historyWeight_nonneg hc0 hc1 hp0 hp1 h

theorem pulseLikelihood_nonneg {c p : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : PulseHistory → ℝ) (hK : ∀ h, 0 ≤ K h) :
    0 ≤ pulseLikelihood c K p := by
  exact InheritanceMoments.pulseLikelihood_nonneg hc0 hc1 hp0 hp1 K hK

theorem pulseLikelihood_total {O : Type*} [Fintype O] (c p : ℝ)
    (K : PulseHistory → O → ℝ) (hK : ∀ h, ∑ o, K h o = 1) :
    ∑ o, pulseLikelihood c (fun h => K h o) p = 1 := by
  exact InheritanceMoments.pulseLikelihood_total c p K hK

theorem historyWeight_quadratic (c p : ℝ) (h : PulseHistory) :
    historyWeight c p h = (historyCoefficients c h).1 +
      (historyCoefficients c h).2.1 * p + (historyCoefficients c h).2.2 * p ^ 2 := by
  exact InheritanceMoments.historyWeight_quadratic c p h

theorem continuous_historyWeight (c : ℝ) (h : PulseHistory) :
    Continuous (fun p : unitInterval => historyWeight c p h) := by
  exact InheritanceMoments.continuous_historyWeight c h

theorem historyAverage_eq (μ : Law) (c : ℝ) (h : PulseHistory) :
    (∫ p : unitInterval, historyWeight c p h ∂(μ : Measure unitInterval)) =
      (historyCoefficients c h).1 + (historyCoefficients c h).2.1 * moment μ 1 +
      (historyCoefficients c h).2.2 * moment μ 2 := by
  exact InheritanceMoments.historyAverage_eq μ c h

theorem pulseAverage_eq (μ : Law) (c : ℝ) (K : PulseHistory → ℝ) :
    pulseAverage μ c K = ∑ h,
      ((historyCoefficients c h).1 + (historyCoefficients c h).2.1 * moment μ 1 +
       (historyCoefficients c h).2.2 * moment μ 2) * K h := by
  exact InheritanceMoments.pulseAverage_eq μ c K

theorem pulseAverage_eq_of_moments {μ ν : Law}
    (hm : moment μ 1 = moment ν 1) (hs : moment μ 2 = moment ν 2)
    (c : ℝ) (K : PulseHistory → ℝ) : pulseAverage μ c K = pulseAverage ν c K := by
  exact InheritanceMoments.pulseAverage_eq_of_moments hm hs c K

theorem oneAverage_eq (μ : Law) (K : Bool → ℝ) :
    oneAverage μ K = oneLikelihood K (moment μ 1) := by
  exact InheritanceMoments.oneAverage_eq μ K

theorem multilocus_equivalence {L : Type*} [Fintype L] {μ ν : Law}
    (hm : moment μ 1 = moment ν 1) (hs : moment μ 2 = moment ν 2)
    (c : L → ℝ) (K : L → PulseHistory → ℝ) :
    ∏ l, pulseAverage μ (c l) (K l) = ∏ l, pulseAverage ν (c l) (K l) := by
  exact InheritanceMoments.multilocus_equivalence hm hs c K

theorem second_zero_of_mean_zero (μ : Law) (hm : moment μ 1 = 0) : moment μ 2 = 0 := by
  exact InheritanceMoments.second_zero_of_mean_zero μ hm

theorem second_pos_of_mean_ne_zero (μ : Law) (hm : moment μ 1 ≠ 0) : 0 < moment μ 2 := by
  exact InheritanceMoments.second_pos_of_mean_ne_zero μ hm

theorem supportPoint_nonneg (μ : Law) : 0 ≤ supportPoint μ := by
  exact InheritanceMoments.supportPoint_nonneg μ

theorem supportPoint_le_one (μ : Law) : supportPoint μ ≤ 1 := by
  exact InheritanceMoments.supportPoint_le_one μ

theorem supportWeight_nonneg (μ : Law) : 0 ≤ supportWeight μ := by
  exact InheritanceMoments.supportWeight_nonneg μ

theorem supportWeight_le_one (μ : Law) : supportWeight μ ≤ 1 := by
  exact InheritanceMoments.supportWeight_le_one μ

theorem compressed_mean (μ : Law) : supportWeight μ * supportPoint μ = moment μ 1 := by
  exact InheritanceMoments.compressed_mean μ

theorem compressed_second (μ : Law) : supportWeight μ * supportPoint μ ^ 2 = moment μ 2 := by
  exact InheritanceMoments.compressed_second μ

theorem twoPoint_moment (x w : unitInterval) (k : ℕ) :
    moment (twoPointLaw x w) k = (w : ℝ) * (x : ℝ) ^ k + (1 - (w : ℝ)) * 0 ^ k := by
  exact InheritanceMoments.twoPoint_moment x w k

theorem project_support (μ : Law) :
    (Set.projIcc 0 1 zero_le_one (supportPoint μ) : ℝ) = supportPoint μ ∧
    (Set.projIcc 0 1 zero_le_one (supportWeight μ) : ℝ) = supportWeight μ := by
  exact InheritanceMoments.project_support μ

theorem compressed_sameMoments (μ : Law) : SameMoments μ (compressedLaw μ) 2 := by
  exact InheritanceMoments.compressed_sameMoments μ

theorem two_atom_representation (μ : Law) :
    ∃ x w : unitInterval, SameMoments μ (twoPointLaw x w) 2 := by
  exact InheritanceMoments.two_atom_representation μ

theorem two_call_reduction (μ : Law) :
    0 ≤ supportPoint μ ∧ supportPoint μ ≤ 1 ∧
    0 ≤ supportWeight μ ∧ supportWeight μ ≤ 1 ∧
    ∀ c K, pulseAverage μ c K =
      (1 - supportWeight μ) * pulseLikelihood c K 0 +
      supportWeight μ * pulseLikelihood c K (supportPoint μ) := by
  exact InheritanceMoments.two_call_reduction μ

theorem zero_variance_single_call (μ : Law) (hv : variance μ = 0)
    (c : ℝ) (K : PulseHistory → ℝ) :
    pulseAverage μ c K = pulseLikelihood c K (moment μ 1) := by
  exact InheritanceMoments.zero_variance_single_call μ hv c K

theorem interior_bounds {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : m ^ 2 < s) (hs : s < m) :
    0 < interiorLower m s ∧ interiorLower m s < m ∧
    m < interiorUpper m s ∧ interiorUpper m s < 1 ∧
    0 < interiorWeight m s ∧ interiorWeight m s < 1 := by
  exact InheritanceMoments.interior_bounds hm0 hm1 hv hs

theorem interior_moments {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hv : m ^ 2 < s) (hs : s < m) :
    interiorWeight m s * interiorUpper m s +
      (1 - interiorWeight m s) * interiorLower m s = m ∧
    interiorWeight m s * interiorUpper m s ^ 2 +
      (1 - interiorWeight m s) * interiorLower m s ^ 2 = s := by
  exact InheritanceMoments.interior_moments hm0 hm1 hv hs

theorem twoNode_moment (x y w : unitInterval) (k : ℕ) :
    moment (twoNodeLaw x y w) k =
      (w : ℝ) * (y : ℝ) ^ k + (1 - (w : ℝ)) * (x : ℝ) ^ k := by
  exact InheritanceMoments.twoNode_moment x y w k

theorem interior_two_call_reduction (μ : Law)
    (hm0 : 0 < moment μ 1) (hm1 : moment μ 1 < 1)
    (hv : moment μ 1 ^ 2 < moment μ 2) (hs : moment μ 2 < moment μ 1) :
    ∃ x y w : unitInterval,
      (0 < (x : ℝ) ∧ (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < 1 ∧
       0 < (w : ℝ) ∧ (w : ℝ) < 1) ∧
      SameMoments μ (twoNodeLaw x y w) 2 ∧
      ∀ c K, pulseAverage μ c K =
        (1 - (w : ℝ)) * pulseLikelihood c K x + (w : ℝ) * pulseLikelihood c K y := by
  exact InheritanceMoments.interior_two_call_reduction μ hm0 hm1 hv hs

theorem withinProbability_from_history (c a b p : ℝ) :
    pulseLikelihood c (withinEmission a b) p = withinProbability c a b p := by
  exact InheritanceMoments.withinProbability_from_history c a b p

theorem crossProbability_from_route (a p : ℝ) :
    oneLikelihood (fun h => if h then a else 0) p = crossProbability a p := by
  exact InheritanceMoments.crossProbability_from_route a p

theorem crossAverage_eq (μ : Law) (a : ℝ) : crossAverage μ a = a * moment μ 1 := by
  exact InheritanceMoments.crossAverage_eq μ a

theorem withinAverage_eq (μ : Law) (c a b : ℝ) :
    withinAverage μ c a b =
      c + (1 - c) * (a * moment μ 2 + b * (1 - 2 * moment μ 1 + moment μ 2)) := by
  exact InheritanceMoments.withinAverage_eq μ c a b

theorem variance_effect (μ : Law) (c a b : ℝ) :
    withinAverage μ c a b - withinProbability c a b (moment μ 1) =
      (1 - c) * (a + b) * variance μ := by
  exact InheritanceMoments.variance_effect μ c a b

theorem variance_detectable (μ : Law) {c a b : ℝ} (hc : c < 1) (hab : 0 < a + b) :
    withinAverage μ c a b = withinProbability c a b (moment μ 1) ↔ variance μ = 0 := by
  exact InheritanceMoments.variance_detectable μ hc hab

theorem recover_moments (μ : Law) {c a b : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 1) (hab : a + b ≠ 0) :
    moment μ 1 = crossAverage μ a / a ∧
    moment μ 2 = ((withinAverage μ c a b - c) / (1 - c) - b +
      2 * b * (crossAverage μ a / a)) / (a + b) := by
  exact InheritanceMoments.recover_moments μ ha hc hab

theorem observables_iff_moments (μ ν : Law) {c a b : ℝ}
    (hc : c < 1) (ha : 0 < a) (hb : 0 ≤ b) :
    (crossAverage μ a = crossAverage ν a ∧ withinAverage μ c a b = withinAverage ν c a b) ↔
      (moment μ 1 = moment ν 1 ∧ moment μ 2 = moment ν 2) := by
  exact InheritanceMoments.observables_iff_moments μ ν hc ha hb

theorem examples_sameMoments : SameMoments exampleLawA exampleLawB 2 := by
  exact InheritanceMoments.examples_sameMoments

theorem examples_distinct : exampleLawA ≠ exampleLawB := by
  exact InheritanceMoments.examples_distinct

theorem example_atoms_interior :
    (0 < (quarter : ℝ) ∧ (quarter : ℝ) < 1) ∧
    (0 < (threeQuarters : ℝ) ∧ (threeQuarters : ℝ) < 1) ∧
    (0 < (eighth : ℝ) ∧ (eighth : ℝ) < 1) ∧
    (0 < (twoThirds : ℝ) ∧ (twoThirds : ℝ) < 1) ∧
    (0 < (half : ℝ) ∧ (half : ℝ) < 1) ∧
    (0 < (nineThirteenths : ℝ) ∧ (nineThirteenths : ℝ) < 1) := by
  exact InheritanceMoments.example_atoms_interior

theorem distinct_indistinguishable_laws : exampleLawA ≠ exampleLawB ∧
    ∀ c K, pulseAverage exampleLawA c K = pulseAverage exampleLawB c K := by
  exact InheritanceMoments.distinct_indistinguishable_laws

theorem pair_contrast {k : ℕ} {c : DNA} (hc : c ≠ neutral) (s : ℝ)
    (t : Fin k → ℝ) (x : Fin k → DNA) :
    pairContrast c s t x = Real.exp (-s * ∑ i, t i) := by
  exact InheritanceMoments.pair_contrast hc s t x

theorem response_eq {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (D : Arms Ω k)
    {c : DNA} (hc : c ≠ neutral) (s τ : ℝ) (σ : Flags k) :
    response D c s τ σ = Real.exp (-s * (k * τ)) * lagTransform D s σ := by
  exact InheritanceMoments.response_eq D hc s τ σ

theorem wait_event {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hk : 0 < k) (hs : 0 < s) (hT : 0 < T) :
    (1 - Real.exp (-s*T))^k ≤ (D.law : Measure Ω).real
      {ω | ∀ i, D.wait ω i ≤ T / k} := by
  exact InheritanceMoments.wait_event h hk hs hT

theorem lag_integrable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hs : 0 < s) (σ : Flags k) :
    Integrable (fun ω => Real.exp (-s * ∑ i, D.lag σ ω i)) (D.law : Measure Ω) := by
  exact InheritanceMoments.lag_integrable h hs σ

theorem lag_lower {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hk : 0 < k) (hs : 0 < s) (hT : 0 < T) :
    (Real.exp (-s*T) * (1 - Real.exp (-s*T)))^k ≤ lagTransform D s (allLeft k) := by
  exact InheritanceMoments.lag_lower h hk hs hT

theorem lag_upper {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hs : 0 < s) (σ : Flags k) (hn : σ ≠ allLeft k) :
    |lagTransform D s σ| ≤ Real.exp (-s*T)^(3*k) := by
  exact InheritanceMoments.lag_upper h hs σ hn

theorem contrast_positive {k : ℕ} {K : Flags k → ℝ} {u : ℝ} (hk : 0 < k)
    (h0 : 0 < u) (h1 : u < 1/2) (hl : (u*(1-u))^k ≤ K (allLeft k))
    (hu : ∀ σ, σ ≠ allLeft k → |K σ| ≤ u^(3*k)) :
    0 < contrast K := by
  exact InheritanceMoments.contrast_positive hk h0 h1 hl hu

theorem response_positive {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {c : DNA} {s T : ℝ} (h : Separated D s T) (hc : c ≠ neutral) (hk : 0 < k)
    (hs : 0 < s) (hT : 0 < T) (hu : 1 < s*T) (τ : ℝ) :
    0 < contrast (response D c s τ) := by
  exact InheritanceMoments.response_positive h hc hk hs hT hu τ

theorem mixed_top {μ ν : Law} {k : ℕ} (h : ∀ i, i < k → moment μ i = moment ν i)
    (a b : ℕ) (hab : a + b = k) :
    mixedMoment μ a b - mixedMoment ν a b =
      (-1 : ℝ)^b * (moment μ k - moment ν k) := by
  exact InheritanceMoments.mixed_top h a b hab

theorem routing_top {μ ν : Law} {k : ℕ} (h : ∀ i, i < k → moment μ i = moment ν i)
    (K : Flags k → ℝ) :
    routingAverage μ leftFlags rightFlags K - routingAverage ν leftFlags rightFlags K =
      contrast K * (moment μ k - moment ν k) := by
  exact InheritanceMoments.routing_top h K

theorem score_top {μ ν : Law} {k : ℕ} (h : ∀ i, i < k → moment μ i = moment ν i)
    (C : ∀ j, Flags j → ℝ) (w : ℝ) (K : Flags k → ℝ) :
    score μ k C w K - score ν k C w K =
      w * (contrast K * (moment μ k - moment ν k)) := by
  exact InheritanceMoments.score_top h C w K

theorem design_iff {Ω : Type*} [MeasurableSpace Ω] (μ ν : Law) (n : ℕ)
    (D : ∀ k, Arms Ω k) (C : ℕ → ∀ j, Flags j → ℝ) (w : ℕ → ℝ)
    {c : DNA} {s T : ℝ} (hc : c ≠ neutral) (hs : 0 < s) (hT : 0 < T) (hu : 1 < s*T)
    (h : ∀ k, 0 < k → k ≤ n → Separated (D k) s T)
    (hw : ∀ k, 0 < k → k ≤ n → 0 < w k) (τ : ℝ) :
    (∀ k, 0 < k → k ≤ n →
      score μ k (C k) (w k) (response (D k) c s τ) =
      score ν k (C k) (w k) (response (D k) c s τ)) ↔ SameMoments μ ν n := by
  exact InheritanceMoments.design_iff μ ν n D C w hc hs hT hu h hw τ

end InheritanceMomentsChallenge
