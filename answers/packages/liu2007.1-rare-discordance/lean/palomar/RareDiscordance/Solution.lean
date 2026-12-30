module

public import RareDiscordance.Mechanisms
public import RareDiscordance.Projection
public import RareDiscordance.Integration
public import RareDiscordance.Posterior
public import RareDiscordance.Results
public import RareDiscordance.Hierarchies
public import RareDiscordance.Tests

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace RareDiscordanceChallenge
open RareDiscordance
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem blend_law {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : K) (p h : X → K) (he : 0 ≤ e ∧ e ≤ 1)
    (hp : ProbabilityVector p) (hh : ProbabilityVector h) :
    ProbabilityVector (blend e p h) := by
  exact RareDiscordance.blend_law e p h he hp hh

theorem pooled_laws {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*} [Fintype Y]
    (r : Y → K) (H : Y → X → K)
    (hr : ∀ j, 0 ≤ r j) (hh : ∀ j, ProbabilityVector (H j))
    (he : 0 < ∑ j, r j) (p : X → K) :
    ∃ h, ProbabilityVector h ∧ ∀ x, (1 - ∑ j, r j) * p x + ∑ j, r j * H j x =
      blend (∑ j, r j) p h x := by
  exact RareDiscordance.pooled_laws r H hr hh he p

theorem mechanism_law {X J : Type*} [Fintype J]
    [Fintype X] (p : X → ℝ) (H : J → X → ℝ)
    (hp : ProbabilityVector p) (hh : ∀ j, ProbabilityVector (H j))
    (B : ℝ) (hB : B ≤ 1) (w : J → ℝ) (hw : w ∈ rareWeights B) :
    ProbabilityVector (mechanismLaw p H w) := by
  exact RareDiscordance.mechanism_law p H hp hh B hB w hw

theorem mechanism_alias {X K : Type*} [Field K]
    (p h : X → K) (a b : K) :
    blend (a+b) p h = fun x => (1 - (a + b)) * p x + a * h x + b * h x := by
  exact RareDiscordance.mechanism_alias p h a b

theorem mechanism_identifiability {X J : Type*} [Fintype J]
    (p : X → ℝ) (H : J → X → ℝ) (B : ℝ) (hB : 0 < B) :
    Set.InjOn (mechanismLaw p H) (rareWeights B) ↔
      ∀ d, effect p H d = 0 → d = 0 := by
  exact RareDiscordance.mechanism_identifiability p H B hB

theorem kingman_falls (j : ℕ) (hj : 0 < j) :
    j.choose 2 < (j + 1).choose 2 := by
  exact RareDiscordance.kingman_falls j hj

theorem layer_law {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p) (k : ℕ) (hk : k ≤ L) :
    Within q (L - k) (layers q p L k) := by
  exact RareDiscordance.layer_law hq hp k hk

theorem branch_law {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    ProbabilityVector (propagateBranch q p L x) := by
  exact RareDiscordance.branch_law hq hp x hx

theorem branch_endpoints {X : Type*} [Fintype X]
    (q : X → X → ℕ) (p : X → ℝ) (L : ℕ) :
    propagateBranch q p L 1 = p ∧ propagateBranch q p L 0 = layers q p L L := by
  exact RareDiscordance.branch_endpoints q p L

theorem branch_forward {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p) (z : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => propagateBranch q p L (Real.exp (-s)) z)
      (forward q (propagateBranch q p L (Real.exp (-t))) z) t := by
  exact RareDiscordance.branch_forward hq hp z t

theorem branch_unique {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p)
    (f : ℝ → X → ℝ) (h₀ : f 0 = p) (hc : ContinuousOn f (Set.Ici 0))
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (forward q (f t)) (Set.Ici t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    f t = propagateBranch q p L (Real.exp (-t)) := by
  exact RareDiscordance.branch_unique hq hp f h₀ hc hf t ht

theorem branch_mode {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p) (f : X → ℝ) (c : ℝ)
    (hf : ∀ x, (∑ z, q x z * f z) - risk q x * f x = c * f x) (t : ℝ) :
    meanScore (propagateBranch q p L (Real.exp (-t))) f =
      Real.exp (c * t) * meanScore p f := by
  exact RareDiscordance.branch_mode hq hp f c hf t

theorem terminal_conservation {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p) (f : X → ℝ)
    (hf : ∀ x, (∑ z, q x z * f z) = risk q x * f x) :
    meanScore (propagateBranch q p L 0) f = meanScore p f := by
  exact RareDiscordance.terminal_conservation hq hp f hf

theorem phase_projection {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}
    (hq : Falling q) (hp : Within q L p)
    (U : X → ℝ) (hU : ∀ x, (∑ z, q x z * U z) - risk q x * U x = -1 * U x)
    (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    channel (fun x => triple i (U x)) (propagateBranch q p L (Real.exp (-t))) =
      triple i (Real.exp (-t) * meanScore p U) := by
  exact RareDiscordance.phase_projection hq hp U hU i t ht

theorem beta_integral {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u v : ℕ) :
    ∫ x, x ^ u * (1 - x) ^ v ∂betaMeasure a b = (betaMoment a b u v : ℝ) := by
  exact RareDiscordance.beta_integral ha hb u v

theorem beta_product {I : Type*} [Fintype I]
    (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (d : Powers I) :
    ∫ x, monomial d x ∂betaPrior a b = betaProduct a b d := by
  exact RareDiscordance.beta_product a b ha hb d

theorem dirichlet_split {m : ℕ} (a d : Counts (m + 1)) (ha : 0 < total (Fin.tail a)) :
    dirichletMoment a d = betaMoment (a 0) (total (Fin.tail a)) (d 0)
      (total (Fin.tail d)) * dirichletMoment (Fin.tail a) (Fin.tail d) := by
  exact RareDiscordance.dirichlet_split a d ha

theorem predictive_update {m : ℕ}
    (a d : Counts m) (g : Fin m) :
    dirichletMoment a (bump d g) =
      ((a g : ℚ) + d g) / ((total a : ℚ) + total d) * dirichletMoment a d := by
  exact RareDiscordance.predictive_update a d g

theorem predictive_mass {m : ℕ}
    [Nonempty (Fin m)] (a d : Counts m) (ha : ∀ g, 0 < a g) :
    ∑ g, dirichletMoment a (bump d g) = dirichletMoment a d := by
  exact RareDiscordance.predictive_mass a d ha

theorem integrated_propagate {I X : Type*} [Fintype I] [Fintype X]
    (a b : I → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (inc : X → Powers I) (ls : List (X → ℝ)) (d : Powers I) :
    Integrable (integratedModel inc ls d) (betaPrior a b) ∧
      ∫ x, integratedModel inc ls d x ∂betaPrior a b =
        propagate inc (betaProduct a b) ls d := by
  exact RareDiscordance.integrated_propagate a b ha hb inc ls d

theorem propagate_assignments {I X : Type*} [Fintype X]
    (inc : X → Powers I) (pay : Powers I → ℝ)
    (ls : List (X → ℝ)) (d : Powers I) :
    propagate inc pay ls d = ∑ z : Fin ls.length → X,
      (∏ i, ls.get i (z i)) * pay (d + ∑ i, inc (z i)) := by
  exact RareDiscordance.propagate_assignments inc pay ls d

theorem count_update_expansion {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (d : Counts m) :
    coefficients p eps ls d =
      ∑ z : Fin ls.length → Option (Fin m),
        if countFlags z = d then explicitWeight p eps ls z else 0 := by
  exact RareDiscordance.count_update_expansion p eps ls d

theorem integrated_count_expansion {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (a : Counts m) (b : ℕ) :
    boundedEvidence p eps ls a b =
      ∑ z : Fin ls.length → Option (Fin m),
        if total (countFlags z) ≤ b then
          explicitWeight p eps ls z * dirichletMoment a (countFlags z)
        else 0 := by
  exact RareDiscordance.integrated_count_expansion p eps ls a b

theorem full_evidence {m : ℕ}
    (p : Law m) (eps : ℚ) (a : Counts m) (ls : List (Likelihood m)) :
    boundedEvidence p eps ls a ls.length = ∑ z, flagMass p eps a ls z := by
  exact RareDiscordance.full_evidence p eps a ls

theorem marker_posterior {m : ℕ}
    (p : Law m) (eps : ℚ) (a : Counts m) (ls : List (Likelihood m))
    (i : Fin ls.length) :
    markerLikelihood p eps a ls i / boundedEvidence p eps ls a ls.length =
      mass (normalized (flagMass p eps a ls)) (atLocus i) := by
  exact RareDiscordance.marker_posterior p eps a ls i

theorem posterior_count {m n : ℕ}
    (w : (Fin n → Option (Fin m)) → ℚ) :
    ∑ i, mass w (atLocus i) = ∑ z, w z * total (countFlags z) := by
  exact RareDiscordance.posterior_count w

theorem count_binomial {m : ℕ}
    [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g)
    (eps : ℚ) (n d : ℕ) :
    countWeight a eps n d = binomialWeight eps n d := by
  exact RareDiscordance.count_binomial a ha eps n d

theorem prior_tail {m : ℕ}
    [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g)
    (eps : ℚ) (n b : ℕ) :
    ∑ z : Fin n → Option (Fin m),
      (if b < total (countFlags z) then assignmentPrior eps a z else 0) =
      binomialTail n b eps := by
  exact RareDiscordance.prior_tail a ha eps n b

theorem binomial_truncation {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (a : Counts m) (b : ℕ)
    (bound : Fin ls.length → ℚ) (hp : IsLaw p)
    (he : 0 ≤ eps ∧ eps ≤ 1) (ha : ∀ g, 0 < a g)
    (hbound : ∀ i, 0 ≤ bound i ∧ ∀ g, 0 ≤ ls.get i g ∧ ls.get i g ≤ bound i) :
    0 ≤ boundedEvidence p eps ls a ls.length - boundedEvidence p eps ls a b ∧
    boundedEvidence p eps ls a ls.length - boundedEvidence p eps ls a b ≤
      (∏ i, bound i) * binomialTail ls.length b eps := by
  exact RareDiscordance.binomial_truncation p eps ls a b bound hp he ha hbound

theorem dominance {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : X → K) (e : K) (hp : ProbabilityVector p)
    (hr : ProbabilityVector r) (he : 0 ≤ e) :
    Compatible e p r ↔ ∀ x, (1 - e) * p x ≤ r x := by
  exact RareDiscordance.dominance p r e hp hr he

theorem mixture_dominance {m : ℕ} (p r : Law m) (eps : ℚ)
    (hp : IsLaw p) (hr : IsLaw r) (h : 0 ≤ eps ∧ eps ≤ 1) :
    Fits eps p r ↔ ∀ g, (1 - eps) * p g ≤ r g := by
  exact RareDiscordance.mixture_dominance p r eps hp hr h

theorem cutoff_exists {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : X → K) (hp : ProbabilityVector p) :
    ∃ c, IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} c := by
  exact RareDiscordance.cutoff_exists p r hp

theorem least_mass {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : X → K) (cutoff : K) (hp : ProbabilityVector p)
    (hr : ProbabilityVector r)
    (hmax : IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} cutoff) :
    IsLeast {e | 0 ≤ e ∧ e ≤ 1 ∧ Compatible e p r} cutoff := by
  exact RareDiscordance.least_mass p r cutoff hp hr hmax

theorem least_affected_mass {m : ℕ} (p r : Law m) (cutoff : ℚ)
    (hp : IsLaw p) (hr : IsLaw r)
    (hmax : IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} cutoff) :
    IsLeast {eps | 0 ≤ eps ∧ eps ≤ 1 ∧ Fits eps p r} cutoff := by
  exact RareDiscordance.least_affected_mass p r cutoff hp hr hmax

theorem event_bound {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : X → K) (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (A : Finset X) : mass p A - mass q A ≤ distance p q := by
  exact RareDiscordance.event_bound p q hp hq A

theorem attaining_side {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : X → K) (hp : ProbabilityVector p) (hq : ProbabilityVector q) :
    distance p q = mass p (positiveSide p q) - mass q (positiveSide p q) := by
  exact RareDiscordance.attaining_side p q hp hq

theorem intersection {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : X → K) (e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e ∧ e ≤ 1) :
    (∃ r, ProbabilityVector r ∧ Compatible e p r ∧ Compatible e q r) ↔
      (1 - e) * distance p q ≤ e := by
  exact RareDiscordance.intersection p q e hp hq he

theorem overlap_threshold {m : ℕ} (p q : Law m) (eps : ℚ)
    (hp : IsLaw p) (hq : IsLaw q) (he : 0 ≤ eps ∧ eps < 1) :
    (∃ r : Law m, IsLaw r ∧ Fits eps p r ∧ Fits eps q r) ↔
      (1 - eps) * tv p q ≤ eps := by
  exact RareDiscordance.overlap_threshold p q eps hp hq he

theorem robust_gap {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q r s : X → K) (e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e)
    (hr : Compatible e p r) (hs : Compatible e q s) :
    (1 - e) * distance p q - e ≤
      mass r (positiveSide p q) - mass s (positiveSide p q) := by
  exact RareDiscordance.robust_gap p q r s e hp hq he hr hs

theorem event_separation {m : ℕ} (p q r s : Law m) (eps : ℚ)
    (hp : IsLaw p) (hq : IsLaw q) (he : 0 ≤ eps ∧ eps ≤ 1)
    (hr : Fits eps p r) (hs : Fits eps q s) :
    (1 - eps) * tv p q - eps ≤
      eventMass r (favored p q) - eventMass s (favored p q) := by
  exact RareDiscordance.event_separation p q r s eps hp hq he hr hs

theorem normalized_law {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : X → K) (hw : ∀ x, 0 ≤ w x) (he : 0 < ∑ x, w x) :
    ProbabilityVector (normalized w) := by
  exact RareDiscordance.normalized_law w hw he

theorem posterior_bounds {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w lo hi : X → K) (h₀ : ∀ x, 0 ≤ lo x)
    (hl : ∀ x, lo x ≤ w x) (hu : ∀ x, w x ≤ hi x) (he : 0 < ∑ x, lo x) (i : X) :
    lo i / (∑ j, hi j) ≤ normalized w i ∧ normalized w i ≤ hi i / (∑ j, lo j) := by
  exact RareDiscordance.posterior_bounds w lo hi h₀ hl hu he i

theorem posterior_distance {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w v : X → K) (h₀ : ∀ x, 0 ≤ v x)
    (hle : ∀ x, v x ≤ w x) (hv : 0 < ∑ x, v x)
    (T : K) (ht : ∑ x, (w x - v x) ≤ T) :
    distance (normalized w) (normalized v) ≤ T / ((∑ x, v x) + T) := by
  exact RareDiscordance.posterior_distance w v h₀ hle hv T ht

theorem channel_mass {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*} [Fintype Y]
    (M : X → Y → K) (p : X → K)
    (hm : ∀ x, ProbabilityVector (M x)) (hp : ProbabilityVector p) :
    ProbabilityVector (channel M p) := by
  exact RareDiscordance.channel_mass M p hm hp

theorem channel_mean {X K : Type*} [Fintype X] [Field K] {Y : Type*} [Fintype Y]
    (M : X → Y → K) (r : X → K) (f : Y → K) (g : X → K)
    (h : ∀ x, meanScore (M x) f = g x) :
    meanScore (channel M r) f = meanScore r g := by
  exact RareDiscordance.channel_mean M r f g h

theorem channel_event {X K : Type*} [Fintype X] [Field K] {Y : Type*} [Fintype Y]
    (M : X → Y → K) (r : X → K) (f : Y → K)
    (A : Finset X) [DecidableEq X]
    (h : ∀ x, meanScore (M x) f = if x ∈ A then 1 else 0) :
    meanScore (channel M r) f = mass r A := by
  exact RareDiscordance.channel_event M r f A h

theorem inverse_gap {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*} [Fintype Y]
    (M : X → Y → K) (r s p q : X → K) (f : Y → K) [DecidableEq X]
    (e : K) (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e)
    (hr : Compatible e p r) (hs : Compatible e q s)
    (h : ∀ x, meanScore (M x) f = if x ∈ positiveSide p q then 1 else 0) :
    (1 - e) * distance p q - e ≤
      meanScore (channel M r) f - meanScore (channel M s) f := by
  exact RareDiscordance.inverse_gap M r s p q f e hp hq he hr hs h

theorem observable_overlap {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Y : Type*}
    (M : X → Y → K) (p q : X → K) (e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e ∧ e ≤ 1)
    (injective : Function.Injective (channel M)) :
    (∃ r s, ProbabilityVector r ∧ ProbabilityVector s ∧
      Compatible e p r ∧ Compatible e q s ∧ channel M r = channel M s) ↔
      (1 - e) * distance p q ≤ e := by
  exact RareDiscordance.observable_overlap M p q e hp hq he injective

theorem clade_characterization {Y : Type*} [Fintype Y] {C : Finset (Finset Y)}
    (hC : Hierarchy C) (A : Finset Y) :
    A ∈ C ↔ A.Nonempty ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z ∉ A, Displays C x y z := by
  exact RareDiscordance.clade_characterization hC A

theorem hierarchy_separation {Y : Type*} [Fintype Y] {C D : Finset (Finset Y)}
    (hC : Hierarchy C) (hD : Hierarchy D) (hd : C ≠ D) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬(Displays C x y z ↔ Displays D x y z) := by
  exact RareDiscordance.hierarchy_separation hC hD hd

theorem restricted_distance {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : X → K) (hp : ProbabilityVector p)
    (hq : ProbabilityVector q) (f : X → Fin 3) (i j : Fin 3) (hne : i ≠ j)
    (x y u : K) (hx : x ≤ u) (hy : y ≤ u)
    (ep : marginal f p = triple i x) (eq : marginal f q = triple j y) :
    1 - u ≤ distance p q := by
  exact RareDiscordance.restricted_distance p q hp hq f i j hne x y u hx hy ep eq

theorem common_component {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q c p' q' : X → K) (u : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (hp' : ProbabilityVector p') (hq' : ProbabilityVector q') (hu : u ≤ 1)
    (ep : p = blend (1 - u) c p') (eq : q = blend (1 - u) c q') :
    distance p q ≤ 1 - u := by
  exact RareDiscordance.common_component p q c p' q' u hp hq hp' hq' hu ep eq

theorem triple_distance {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i j : Fin 3) (u : K) (hne : i ≠ j) (hu : 0 ≤ u ∧ u ≤ 1) :
    IsLeast {d | ∃ x y, 0 ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ u ∧
      d = distance (triple i x) (triple j y)} (1 - u) := by
  exact RareDiscordance.triple_distance i j u hne hu

theorem triple_minimum_distance (i j : Fin 3) (survivalBound : ℚ)
    (hij : i ≠ j) (hb : 0 ≤ survivalBound ∧ survivalBound ≤ 1) :
    IsLeast {d | ∃ x y, 0 ≤ x ∧ x ≤ survivalBound ∧
      0 ≤ y ∧ y ≤ survivalBound ∧ d = tv (tripleLaw i x) (tripleLaw j y)}
      (1 - survivalBound) := by
  exact RareDiscordance.triple_minimum_distance i j survivalBound hij hb

theorem topology_separation {Y X : Type*} [Fintype Y] [Fintype X] {C D : Finset (Finset Y)}
    (f : Y → Y → Y → X → Fin 3) (u : ℝ)
    (p q : X → ℝ) (hp : TripleModel f u C p) (hq : TripleModel f u D q) (hd : C ≠ D) :
    1 - u ≤ distance p q := by
  exact RareDiscordance.topology_separation f u p q hp hq hd

theorem uniform_recovery {Y X : Type*} [Fintype Y] [Fintype X] {C D : Finset (Finset Y)}
    (f : Y → Y → Y → X → Fin 3) (u e : ℝ)
    (p q r : X → ℝ) (hp : TripleModel f u C p) (hq : TripleModel f u D q)
    (hu : u ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) (hg : e < (1 - u) / (2 - u))
    (hr : ProbabilityVector r) (h₁ : Compatible e p r) (h₂ : Compatible e q r) :
    C = D := by
  exact RareDiscordance.uniform_recovery f u e p q r hp hq hu he hg hr h₁ h₂

theorem sharp_threshold {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q c p' q' : X → K) (f : X → Fin 3)
    (i j : Fin 3) (hne : i ≠ j) (u e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q)
    (hp' : ProbabilityVector p') (hq' : ProbabilityVector q')
    (hu : 0 ≤ u ∧ u ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (ep : p = blend (1 - u) c p') (eq : q = blend (1 - u) c q')
    (hi : marginal f p = triple i u) (hj : marginal f q = triple j u) :
    (∃ r, ProbabilityVector r ∧ Compatible e p r ∧ Compatible e q r) ↔
      (1 - u) / (2 - u) ≤ e := by
  exact RareDiscordance.sharp_threshold p q c p' q' f i j hne u e hp hq hp' hq' hu he ep eq hi hj

theorem lower_deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (X : Fin n → Ω → ℝ) (a b m d : ℝ) (hn : 0 < n)
    (hab : a < b) (hd : 0 ≤ d) (hi : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ w ∂μ, X i w ∈ Set.Icc a b)
    (he : ∀ i, m ≤ ∫ w, X i w ∂μ) :
    μ.real {w | ∑ i, X i w ≤ n * (m - d)} ≤
      Real.exp (-2 * n * d ^ 2 / (b - a) ^ 2) := by
  exact RareDiscordance.lower_deviation μ X a b m d hn hab hd hi hm hb he

theorem simultaneous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {I : Type*} [Fintype I] (X : I → Fin n → Ω → ℝ)
    (a b d : ℝ) (m : I → ℝ) (hn : 0 < n) (hab : a < b) (hd : 0 ≤ d)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ w ∂μ, X j i w ∈ Set.Icc a b)
    (he : ∀ j i, m j ≤ ∫ w, X j i w ∂μ) :
    μ.real (⋃ j, {w | ∑ i, X j i w ≤ n * (m j - d)}) ≤
      Fintype.card I * Real.exp (-2 * n * d ^ 2 / (b - a) ^ 2) := by
  exact RareDiscordance.simultaneous μ X a b d m hn hab hd hi hm hb he

theorem calibrated_radius (count n : ℕ) (η : ℝ) (hc : 0 < count) (hn : 0 < n)
    (hη : 0 < η ∧ η ≤ 1) :
    (count : ℝ) * Real.exp (-2 * n *
      (Real.sqrt (Real.log (count / η) / (2 * n))) ^ 2 / (1 - 0) ^ 2) = η := by
  exact RareDiscordance.calibrated_radius count n η hc hn hη

theorem adequacy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Type*} [Fintype X] (p : X → ℝ) (hp : ProbabilityVector p)
    (R : Fin n → X → ℝ) (B : ℝ) (hr : ∀ i, ∃ e, (0 ≤ e ∧ e ≤ B) ∧ Compatible e p (R i))
    (scores : X → Fin n → Ω → ℝ) (η : ℝ) (hn : 0 < n) (hη : 0 < η ∧ η ≤ 1)
    (hi : ∀ j, iIndepFun (scores j) μ) (hm : ∀ j i, AEMeasurable (scores j i) μ)
    (hb : ∀ j i, ∀ᵐ w ∂μ, scores j i w ∈ Set.Icc 0 1)
    (he : ∀ j i, (∫ w, scores j i w ∂μ) = R i j) :
    μ.real (⋃ j, {w | ∑ i, scores j i w ≤ n * ((1 - B) * p j -
      Real.sqrt (Real.log (Fintype.card X / η) / (2 * n)))}) ≤ η := by
  exact RareDiscordance.adequacy μ p hp R B hr scores η hn hη hi hm hb he

theorem pairwise_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (scores : Fin n → Ω → ℝ) (m M : ℝ) (hn : 0 < n) (hgap : M < m)
    (hi : iIndepFun scores μ) (hm : ∀ i, AEMeasurable (scores i) μ)
    (hb : ∀ i, ∀ᵐ w ∂μ, scores i w ∈ Set.Icc 0 1)
    (he : ∀ i, m ≤ ∫ w, scores i w ∂μ) :
    μ.real {w | ∑ i, scores i w ≤ n * ((m + M) / 2)} ≤
      Real.exp (-n * (m - M) ^ 2 / 2) := by
  exact RareDiscordance.pairwise_error μ scores m M hn hgap hi hm hb he

theorem triple_margin {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p r : X → K) (f : X → Fin 3) (i j : Fin 3) (hne : i ≠ j)
    (x u e B : K) (hu : x ≤ u ∧ u ≤ 1) (he : 0 ≤ e ∧ e ≤ B) (hB : B ≤ 1)
    (ep : marginal f p = triple i x) (hr : Compatible e p r) :
    (1 - B) * (1 - u) - B ≤ marginal f r i - marginal f r j := by
  exact RareDiscordance.triple_margin p r f i j hne x u e B hu he hB ep hr

theorem triple_recovery {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X T : Type*} [Fintype X] [Fintype T]
    (p : X → ℝ) (R : Fin n → X → ℝ) (f : T → X → Fin 3)
    (left right : T → Fin 3) (hne : ∀ t, left t ≠ right t)
    (u B : ℝ) (hu : u ≤ 1) (hB : B ≤ 1)
    (clean : ∀ t, ∃ x, x ≤ u ∧ marginal (f t) p = triple (left t) x)
    (rare : ∀ i, ∃ e, (0 ≤ e ∧ e ≤ B) ∧ Compatible e p (R i))
    (scores : T → Fin n → Ω → ℝ) (a b : ℝ) (hn : 0 < n) (hab : a < b)
    (gap : 0 < (1 - B) * (1 - u) - B)
    (hi : ∀ t, iIndepFun (scores t) μ) (hm : ∀ t i, AEMeasurable (scores t i) μ)
    (hb : ∀ t i, ∀ᵐ w ∂μ, scores t i w ∈ Set.Icc a b)
    (he : ∀ t i, (∫ w, scores t i w ∂μ) =
      marginal (f t) (R i) (left t) - marginal (f t) (R i) (right t)) :
    μ.real (⋃ t, {w | ∑ i, scores t i w ≤ 0}) ≤
      Fintype.card T * Real.exp (-2 * n * ((1 - B) * (1 - u) - B) ^ 2 / (b - a) ^ 2) := by
  exact RareDiscordance.triple_recovery μ p R f left right hne u B hu hB clean rare scores a b hn hab gap hi hm hb he

end RareDiscordanceChallenge
