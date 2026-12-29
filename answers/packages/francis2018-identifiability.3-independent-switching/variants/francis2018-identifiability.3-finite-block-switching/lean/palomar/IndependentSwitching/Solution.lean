module

public import IndependentSwitching

@[expose] public section

open scoped BigOperators Classical
open Finset IndependentSwitching
noncomputable section
namespace IndependentSwitchingChallenge
universe u v w z

set_option linter.unusedSectionVars false

section

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

theorem resolution_affine (w : List (Peel X)) (f : (X → X → ℕ) → ℝ) (a b : ℝ) :
    resolutionMean w (fun d => a * f d + b) = a * resolutionMean w f + b := by
  exact IndependentSwitching.resolution_affine w f a b

theorem resolution_signal (w : List (Peel X)) (z : ℝ) (x y : X) :
    resolutionMean w (fun d => z ^ d x y) = pairSignal z w x y := by
  exact IndependentSwitching.resolution_signal w z x y

theorem path_channel_total (μ : ℝ) (a : A) (n : ℕ) :
    (∑ b, pathChannel μ a b n) = 1 := by
  exact IndependentSwitching.path_channel_total μ a n

theorem path_channel_contrast (μ : ℝ) (a b : A) (n : ℕ) :
    Fintype.card A * pathChannel μ a b n - 1 =
      (1 - Fintype.card A * μ) ^ n * (Fintype.card A * indicator a b - 1) := by
  exact IndependentSwitching.path_channel_contrast μ a b n

theorem pair_law_contrast (μ : ℝ) (w : List (Peel X)) (x y : X) (a : A) :
    (Fintype.card A : ℝ) ^ 2 * pairLaw μ w x y a a - 1 =
      ((Fintype.card A : ℝ) - 1) * pairSignal (1 - Fintype.card A * μ) w x y := by
  exact IndependentSwitching.pair_law_contrast μ w x y a

end

section

variable {X : Type u} [DecidableEq X]

theorem pair_kind_test (w : List (Peel X)) (x y : X) :
    (pairKind w x y = .ordinary ↔ pairSignal (1 / 2) w x y = 1 / 4) ∧
    (pairKind w x y = .hybrid ↔
      1 / 16 < pairSignal (1 / 2) w x y ∧ pairSignal (1 / 2) w x y < 1 / 8) := by
  exact IndependentSwitching.pair_kind_test w x y

theorem pair_signal_pos (w : List (Peel X)) (x y : X) (z : ℝ) (hz : 0 < z) :
    0 < pairSignal z w x y := by
  exact IndependentSwitching.pair_signal_pos w x y z hz

theorem hybrid_orientation (t : Peel X) (w : List (Peel X)) (c : X)
    (hab : t.a ≠ t.b) (ha : c ≠ t.a) (hb : c ≠ t.b) (ht : t.hybrid = true) :
    pairSignal 2 (t :: w) t.a c < pairSignal 2 (t :: w) t.b c := by
  exact IndependentSwitching.hybrid_orientation t w c hab ha hb ht

theorem ordered_history_unique (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (hw : orderedHistory pick S w) (hv : orderedHistory pick S v)
    (hh : sameSignals S (1 / 2) w v) (hd : sameSignals S 2 w v) : w = v := by
  exact IndependentSwitching.ordered_history_unique pick S w v hw hv hh hd

theorem pair_polynomial (w : List (Peel X)) (x y : X) :
    ∃ f : Polynomial ℝ, ∀ z : ℝ, pairSignal z w x y = f.eval z := by
  exact IndependentSwitching.pair_polynomial w x y

theorem generic_history_recovery [Finite X] (pick : Set (X × X) → X × X)
    (S : Set X) (n : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ z ∉ E, ∀ w v : List (Peel X),
      w.length ≤ n → v.length ≤ n → orderedHistory pick S w → orderedHistory pick S v →
      sameSignals S z w v → w = v := by
  exact IndependentSwitching.generic_history_recovery pick S n

end

section

variable {X : Type u} [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]

theorem single_site_history_recovery [Finite X] (pick : Set (X × X) → X × X)
    (S : Set X) (n : ℕ) (a : A) (hk : 1 < Fintype.card A) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ μ : ℝ, 1 - Fintype.card A * μ ∉ E →
      ∀ w v : List (Peel X), w.length ≤ n → v.length ≤ n →
      orderedHistory pick S w → orderedHistory pick S v →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairLaw μ w x y a a = pairLaw μ v x y a a) → w = v := by
  exact IndependentSwitching.single_site_history_recovery pick S n a hk

end

section

variable {X : Type u} [DecidableEq X]

theorem radial_extension (w v : List (Peel X)) (x y : X) (R : ℕ) (z : ℝ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1)
    (h : pairSignal z w x y = pairSignal z v x y) (t : ℝ) :
    pairSignal t w x y = pairSignal t v x y := by
  exact IndependentSwitching.radial_extension w v x y R z hw hv hz hs h t

theorem explicit_history_recovery (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (R : ℕ) (z : ℝ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1) (h : sameSignals S z w v) :
    w = v := by
  exact IndependentSwitching.explicit_history_recovery pick S w v R z hw hv ow ov hz hs h

theorem rational_extension (w v : List (Peel X)) (x y : X) (R a b : ℕ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 2^R < a+b)
    (h : pairSignal (a / (b : ℝ)) w x y = pairSignal (a / (b : ℝ)) v x y) (t : ℝ) :
    pairSignal t w x y = pairSignal t v x y := by
  exact IndependentSwitching.rational_extension w v x y R a b hw hv ha hab hc hb h t

theorem rational_history_recovery (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (R a b : ℕ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 2^R < a+b)
    (h : sameSignals S (a / (b : ℝ)) w v) : w = v := by
  exact IndependentSwitching.rational_history_recovery pick S w v R a b hw hv ow ov ha hab hc hb h

theorem rational_mass_collision (N a b : ℕ) (ha : 0 < a) (hab : a < b) (h : a+b ≤ N) :
    let f := fun z : ℝ => (a : ℝ) * z^2 + (N-a-b : ℕ) * z^3 + (b : ℝ) * z^4
    let g := fun z : ℝ => (N : ℝ) * z^3
    a + (N-a-b) + b = N ∧ f (a / (b : ℝ)) = g (a / (b : ℝ)) ∧ f 2 ≠ g 2 := by
  exact IndependentSwitching.rational_mass_collision N a b ha hab h

theorem unknown_fidelity (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (z q : ℝ)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ []) (hz : 0 < z) (hz' : z < 1) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ f : ℝ → ℝ,
      resolutionMean w (fun d => f (z ^ d x y)) =
      resolutionMean v (fun d => f (q ^ d x y))) :
    z = q ∧ w = v := by
  exact IndependentSwitching.unknown_fidelity pick S w v z q ow ov hw hv hz hz' hq hq' h

end

section

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]

theorem two_site_moment (p : I → ℝ) (P : (I → Bool) → FiniteLaw A) (f : A → ℝ) :
    (∑ a, ∑ b, twoSiteMass p P a b * f a * f b) =
      cubeScore p (fun x => mean (P x) f) / 2 ^ Fintype.card I := by
  exact IndependentSwitching.two_site_moment p P f

theorem score_ignores_flip (p q : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hr : ∀ j, j ≠ i → p j = q j) (hg : ∀ y, g (cubeFlip y i) = g y) :
    cubeScore p g = cubeScore q g := by
  exact IndependentSwitching.score_ignores_flip p q g i hr hg

theorem residual_factor (p : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hg : ∀ x, x i = false → g x = 0) :
    cubeScore p g = (1 - p i) * cubeScore (Function.update p i 0) g := by
  exact IndependentSwitching.residual_factor p g i hg

theorem residual_positive (p : I → ℝ) (g : (I → Bool) → ℝ) (i : I)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hi : p i = 0)
    (hz : ∀ x, x i = false → g x = 0) (hg : ∀ x, x i = true → 0 < g x) :
    0 < cubeScore p g := by
  exact IndependentSwitching.residual_positive p g i hp hi hz hg

end

section

variable {I : Type u} [Fintype I] [DecidableEq I] {A : Type v} [Fintype A]
variable {J : Type u} [LinearOrder J] [Fintype J]

theorem named_rates (p q : J → ℝ) (P : (J → Bool) → FiniteLaw A) (f : J → A → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hz : ∀ i x, x i = false → mean (P x) (f i) = 0)
    (hpos : ∀ i x, x i = true → 0 < mean (P x) (f i))
    (hprior : ∀ i j, i < j → ∀ x, mean (P (cubeFlip x j)) (f i) = mean (P x) (f i))
    (h : ∀ a b, twoSiteMass p P a b = twoSiteMass q P a b) :
    p = q := by
  exact IndependentSwitching.named_rates p q P f hp hz hpos hprior h

end

section

variable {X : Type u} [Fintype X] [DecidableEq X] {A : Type v} [Fintype A] [DecidableEq A]
  {I : Type w} [Fintype I] [LinearOrder I]

theorem landmark_rates (p q : I → ℝ) (P : (I → Bool) → FiniteLaw (X → A))
    (x y : I → X) (a : A) (μ : ℝ) (hk : 1 < Fintype.card A)
    (hz : 0 < 1 - Fintype.card A * μ) (hμ : 0 < μ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (d : I → (I → Bool) → ℕ) (l : I → ℕ)
    (hpath : ∀ i b, mean (P b) (fun s => indicator (s (x i)) a * indicator (s (y i)) a) =
      pathChannel μ a a (d i b) / Fintype.card A)
    (short : ∀ i b, b i = false → d i b = l i)
    (long : ∀ i b, b i = true → l i < d i b)
    (prior : ∀ i j, i < j → ∀ b, d i (cubeFlip b j) = d i b)
    (h : ∀ s t, twoSiteMass p P s t = twoSiteMass q P s t) :
    p = q := by
  exact IndependentSwitching.landmark_rates p q P x y a μ hk hz hμ hp d l hpath short long prior h

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [Fintype I] [DecidableEq I] [Fintype A]

theorem product_moment (P : T → FiniteLaw A) (g : I → A → ℝ) (state : I → T) :
    (∑ x : I → A, emissionWeight P state x * productScore g x) =
      conditionalScore P g state := by
  exact IndependentSwitching.product_moment P g state

theorem emission_normalized (P : T → FiniteLaw A) (state : I → T) :
    (∑ x : I → A, emissionWeight P state x) = 1 := by
  exact IndependentSwitching.emission_normalized P state

end

section

variable {O : Type u} {T : Type v} {I : Type w} {A : Type z}
  [Fintype O] [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem block_mass_normalized (W : FiniteLaw O) (P : T → FiniteLaw A)
    (state : O → I → T) : (∑ x : I → A, blockMass W P state x) = 1 := by
  exact IndependentSwitching.block_mass_normalized W P state

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem dual_score (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) (s : T) :
    conditionalScore P (centeredFactor P t rival probe) (fun _ => s) =
      indicator s t := by
  exact IndependentSwitching.dual_score P t rival probe hsep hcover s

theorem centered_factor_bound (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1) (i : I) (a : A) :
    |centeredFactor P t rival probe i a| ≤
      1 / |mean (P t) (probe i) - mean (P (rival i)) (probe i)| := by
  exact IndependentSwitching.centered_factor_bound P t rival probe hp i a

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [Fintype I] [DecidableEq I] [Fintype A]

theorem product_score_bound (g : I → A → ℝ) (C : I → ℝ)
    (hg : ∀ i a, |g i a| ≤ C i) (x : I → A) :
    |productScore g x| ≤ ∏ i, C i := by
  exact IndependentSwitching.product_score_bound g C hg x

theorem conditional_score_bound (P : T → FiniteLaw A) (g : I → A → ℝ)
    (C : I → ℝ) (hg : ∀ i a, |g i a| ≤ C i) (state : I → T) :
    |conditionalScore P g state| ≤ ∏ i, C i := by
  exact IndependentSwitching.conditional_score_bound P g C hg state

end

section

variable {T : Type u} {I : Type v} {A : Type w}
  [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem dual_expectation (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) (s : T) :
    (∑ x : I → A, emissionWeight P (fun _ => s) x *
      productScore (centeredFactor P t rival probe) x) = indicator s t := by
  exact IndependentSwitching.dual_expectation P t rival probe hsep hcover s

end

section

variable {O : Type u} {T : Type v} {I : Type w} {A : Type z}
  [Fintype O] [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem score_perturbation (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T) (g : I → A → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hdual : ∀ s, conditionalScore P g (fun _ => s) = indicator s t)
    (hbound : ∀ s : I → T, |conditionalScore P g s| ≤ B) :
    |observedScore W P state g - initialMass W initial t| ≤
      (B + 1) * changeMass W initial state := by
  exact IndependentSwitching.score_perturbation W P initial state t g B hB hdual hbound

theorem centered_score_perturbation (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) :
    |observedScore W P state (centeredFactor P t rival probe) - initialMass W initial t| ≤
      (scoreBound P t rival probe + 1) * changeMass W initial state := by
  exact IndependentSwitching.centered_score_perturbation W P initial state t rival probe hp hsep hcover

theorem observable_l1_error {X : Type*} [Fintype X]
    (D Dhat f : X → ℝ) (B : ℝ) (hf : ∀ x, |f x| ≤ B) :
    |(∑ x, Dhat x * f x) - ∑ x, D x * f x| ≤
      B * ∑ x, |Dhat x - D x| := by
  exact IndependentSwitching.observable_l1_error D Dhat f B hf

theorem noisy_support_threshold (a ahat w m e eta : ℝ) (hm : 0 < m)
    (hgap : w = 0 ∨ m ≤ w) (herr : |a - w| ≤ e)
    (hdata : |ahat - a| ≤ eta) (he : e + eta < m / 2) :
    m / 2 < ahat ↔ 0 < w := by
  exact IndependentSwitching.noisy_support_threshold a ahat w m e eta hm hgap herr hdata he

theorem support_threshold (a w m e : ℝ) (hm : 0 < m)
    (hgap : w = 0 ∨ m ≤ w) (herr : |a - w| ≤ e) (he : e < m / 2) :
    m / 2 < a ↔ 0 < w := by
  exact IndependentSwitching.support_threshold a w m e hm hgap herr he

end

section

variable {J : Type u} [Fintype J] [DecidableEq J]

theorem heterogeneous_switch_budget (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    1 - noSwitchMass p ≤ switchBudget p := by
  exact IndependentSwitching.heterogeneous_switch_budget p hp

end

section

variable {S : Type u} {J : Type v} {T : Type w} {I : Type z}
  [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq T]

theorem independent_change_budget (rho : FiniteLaw S) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s) :
    changeMass W (fun o => label o.1) trace ≤ switchBudget p := by
  exact IndependentSwitching.independent_change_budget rho p hp W hW label trace hzero

theorem independent_initial_mass (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (t : T) :
    initialMass W (fun o => label o.1) t = initialMass rho label t := by
  exact IndependentSwitching.independent_initial_mass rho p W hW label t

theorem independent_law_exists (rho : FiniteLaw S) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∃ W : FiniteLaw (S × (J → Bool)),
      ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b := by
  exact IndependentSwitching.independent_law_exists rho p hp

theorem independent_change_exact (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s) :
    changeMass W (fun o => label o.1) trace ≤ 1 - noSwitchMass p := by
  exact IndependentSwitching.independent_change_exact rho p W hW label trace hzero

end

section

variable {S : Type u} [Fintype S] [Nonempty S]

theorem uniform_parent_choices (r : ℕ) :
    ∃ rho : FiniteLaw (Fin r → Bool), ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r := by
  exact IndependentSwitching.uniform_parent_choices r

end

section

theorem xor_state_zero {r L : ℕ} (s : Fin r → Bool) (i : Fin L) :
    xorState (s, fun _ => false) i = s := by
  exact IndependentSwitching.xor_state_zero s i

theorem vertex_switch_budget {r L : ℕ} (p : Fin r → ℝ) :
    switchBudget (vertexSwitchProbability (L := L) p) =
      ((L - 1 : ℕ) : ℝ) * ∑ v, p v := by
  exact IndependentSwitching.vertex_switch_budget p

theorem rm_support_recovery {r R L : ℕ} {T : Type u} {A : Type v}
    [DecidableEq T] [Fintype A]
    (hr : r ≤ R)
    (rho : FiniteLaw (Fin r → Bool))
    (hrho : ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r)
    (p : Fin r → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (W : FiniteLaw ((Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool)))
    (hW : ∀ s b, W.mass (s, b) =
      rho.mass s * switchMass (vertexSwitchProbability (L := L) p) b)
    (label : (Fin r → Bool) → T) (P : T → FiniteLaw A)
    (t : T) (rival : Fin L → T) (probe : Fin L → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (hsmall : (scoreBound P t rival probe + 1) *
        (((L - 1 : ℕ) : ℝ) * ∑ v, p v) < (1 / (2 : ℝ) ^ R) / 2) :
    (1 / (2 : ℝ) ^ R) / 2 <
        observedScore W P (fun o i => label (xorState o i))
          (centeredFactor P t rival probe) ↔
      ∃ s, label s = t := by
  exact IndependentSwitching.rm_support_recovery hr rho hrho p hp W hW label P t rival probe hprobe hsep hcover hsmall

theorem vertex_no_switch {r L : ℕ} (p : Fin r → ℝ) :
    noSwitchMass (vertexSwitchProbability (L := L) p) = (∏ i, (1 - p i)) ^ (L-1) := by
  exact IndependentSwitching.vertex_no_switch p

theorem rm_exact {r R L : ℕ} {T : Type u} {A : Type v}
    [DecidableEq T] [Fintype A]
    (hr : r ≤ R)
    (rho : FiniteLaw (Fin r → Bool))
    (hrho : ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r)
    (p : Fin r → ℝ)
    (W : FiniteLaw ((Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool)))
    (hW : ∀ s b, W.mass (s, b) =
      rho.mass s * switchMass (vertexSwitchProbability (L := L) p) b)
    (label : (Fin r → Bool) → T) (P : T → FiniteLaw A)
    (t : T) (rival : Fin L → T) (probe : Fin L → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (hsmall : (scoreBound P t rival probe + 1) *
        (1 - (∏ i, (1 - p i)) ^ (L-1)) < (1 / (2 : ℝ) ^ R) / 2) :
    (1 / (2 : ℝ) ^ R) / 2 <
        observedScore W P (fun o i => label (xorState o i))
          (centeredFactor P t rival probe) ↔
      ∃ s, label s = t := by
  exact IndependentSwitching.rm_exact hr rho hrho p W hW label P t rival probe hprobe hsep hcover hsmall

end

section

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem cube_transition_mask (p : I → ℝ) (x y : I → Bool) :
    cubeTransition p x y = switchMass p (fun i => Bool.xor (x i) (y i)) := by
  exact IndependentSwitching.cube_transition_mask p x y

theorem cube_transition_square (p : I → ℝ) (x y : I → Bool) :
    matrixSquare (cubeTransition p) x y =
      cubeTransition (fun i => squaredRate (p i)) x y := by
  exact IndependentSwitching.cube_transition_square p x y

end

section

theorem squared_rate_range (p : ℝ) (hp : 0 < p ∧ p < 1) (hh : p ≠ 1 / 2) :
    0 < squaredRate p ∧ squaredRate p < 1 / 2 := by
  exact IndependentSwitching.squared_rate_range p hp hh

end

section

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem cube_interval_le (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y z : I → Bool) :
    cubeTransition p x z * cubeTransition p z y ≤
      cubeTransition p x x * cubeTransition p x y := by
  exact IndependentSwitching.cube_interval_le p hp x y z

theorem cube_interval_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y z : I → Bool) :
    cubeTransition p x z * cubeTransition p z y =
        cubeTransition p x x * cubeTransition p x y ↔ cubeBetween x y z := by
  exact IndependentSwitching.cube_interval_iff p hp x y z

theorem square_edge_iff (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hh : ∀ i, p i ≠ 1 / 2)
    (x y : I → Bool) :
    matrixEdge (matrixSquare (cubeTransition p)) x y ↔ ∃ i, y = cubeFlip x i := by
  exact IndependentSwitching.square_edge_iff p hp hh x y

theorem cube_flip_injective (x : I → Bool) : Function.Injective (cubeFlip x) := by
  exact IndependentSwitching.cube_flip_injective x

theorem square_coordinate_test (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hh : ∀ i, p i ≠ 1 / 2)
    (x y : I → Bool) (i : I) :
    matrixSquare (cubeTransition p) x (cubeFlip x i) *
        matrixSquare (cubeTransition p) (cubeFlip x i) y =
      matrixSquare (cubeTransition p) x x * matrixSquare (cubeTransition p) x y ↔
      x i ≠ y i := by
  exact IndependentSwitching.square_coordinate_test p hp hh x y i

theorem edge_rate_recovers (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (x : I → Bool) (i : I) : edgeRate (cubeTransition p) x (cubeFlip x i) = p i := by
  exact IndependentSwitching.edge_rate_recovers p hp x i

end

section

variable {I : Type u} {J : Type v} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem switching_cube_iff (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔
      ∃ sigma : I ≃ J, (∀ i, p i = q (sigma i)) ∧
        ∀ y i, e y (sigma i) = Bool.xor (e (fun _ => false) (sigma i)) (y i) := by
  exact IndependentSwitching.switching_cube_iff p q hp hq hph hqh e

theorem switching_rates_identifiable (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool))
    (he : ∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) :
    ∃ sigma : I ≃ J, ∀ i, p i = q (sigma i) := by
  exact IndependentSwitching.switching_rates_identifiable p q hp hq hph hqh e he

theorem half_kernel_formula (p : I → ℝ) (x y : (I → Bool) × (J → Bool)) :
    halfKernel p x y = cubeTransition p x.1 y.1 / (2 : ℝ) ^ Fintype.card J := by
  exact IndependentSwitching.half_kernel_formula p x y

theorem half_rows_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x y : (I → Bool) × (J → Bool)) :
    sameTransitionRow (halfKernel p) x y ↔ x.1 = y.1 := by
  exact IndependentSwitching.half_rows_iff p hp hh x y

theorem half_class_size (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x : (I → Bool) × (J → Bool)) :
    Fintype.card {y : (I → Bool) × (J → Bool) // sameTransitionRow (halfKernel p) x y} =
      2 ^ Fintype.card J := by
  exact IndependentSwitching.half_class_size p hp hh x

theorem half_aggregate (p : I → ℝ) (x y : I → Bool) (a : J → Bool) :
    (∑ b : J → Bool, halfKernel p (x, a) (y, b)) = cubeTransition p x y := by
  exact IndependentSwitching.half_aggregate p x y a

end

section

variable {I : Type u} {J : Type v} {I' : Type w} {J' : Type z}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']

theorem all_interior_rates_identifiable (p : I → ℝ) (q : I' → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ i, 0 < q i ∧ q i < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ i, q i ≠ 1 / 2)
    (e : ((I → Bool) × (J → Bool)) ≃ ((I' → Bool) × (J' → Bool)))
    (he : ∀ x y, halfKernel p x y = halfKernel q (e x) (e y)) :
    (Fintype.card J = Fintype.card J') ∧
      ∃ sigma : I ≃ I', ∀ i, p i = q (sigma i) := by
  exact IndependentSwitching.all_interior_rates_identifiable p q hp hq hph hqh e he

end

section

theorem shear_involutive : Function.Involutive shearBits := by
  exact IndependentSwitching.shear_involutive

theorem boundary_kernels_conjugate (x y : Bool → Bool) :
    cubeTransition boundaryFrozenRates x y =
      cubeTransition boundaryFlippingRates (shearBits x) (shearBits y) := by
  exact IndependentSwitching.boundary_kernels_conjugate x y

theorem boundary_rates_not_equivalent :
    ¬ ∃ sigma : Bool ≃ Bool, ∀ i, boundaryFrozenRates i = boundaryFlippingRates (sigma i) := by
  exact IndependentSwitching.boundary_rates_not_equivalent

end

end IndependentSwitchingChallenge
