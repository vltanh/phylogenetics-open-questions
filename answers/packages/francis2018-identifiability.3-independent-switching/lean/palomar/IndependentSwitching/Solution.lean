module

public import IndependentSwitching.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace IndependentSwitchingChallenge
open IndependentSwitching
open Finset Matrix Kronecker Polynomial
open scoped Classical

theorem feature_span_top {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (M : Model S A)
    (hP : Nonsingular M) (hE : Separated M) :
    Submodule.span ℝ (Set.range (feature M)) = ⊤ := by
  exact IndependentSwitching.feature_span_top M hP hE

theorem sameWordLaw_moments {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    {T : Type*} [Fintype T] [DecidableEq T]
    (M : Model S A) (N : Model T A) (h : SameWordLaw M N) :
    (∀ u v, gramForm (uniformWeight S) (feature M u) (feature M v) =
      gramForm (uniformWeight T) (feature N u) (feature N v)) ∧
    (∀ a u v, symbolForm (uniformWeight S) M.emission a (feature M u) (feature M v) =
      symbolForm (uniformWeight T) N.emission a (feature N u) (feature N v)) ∧
    (∀ u v, transitionForm (uniformWeight S) M.transition (feature M u) (feature M v) =
      transitionForm (uniformWeight T) N.transition (feature N u) (feature N v)) := by
  exact IndependentSwitching.sameWordLaw_moments M N h

theorem hmm_identifiable {S T A : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  exact IndependentSwitching.hmm_identifiable M N hPM hPN hEM hEN hLaw

theorem state_count_identifiable {S T A : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    Fintype.card S = Fintype.card T := by
  exact IndependentSwitching.state_count_identifiable M N hPM hPN hEM hEN hLaw

theorem finite_word_witness {S T A : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N)
    (hne : ¬ ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j))) :
    ∃ w, wordProbability M w ≠ wordProbability N w := by
  exact IndependentSwitching.finite_word_witness M N hPM hPN hEM hEN hne

theorem block_law {S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S]
    (M : Model S A) (N : Model T A) (n : ℕ)
    (hsize : Fintype.card S + Fintype.card T ≤ n+1) :
    SameWordLaw M N ↔ ∀ w : List A, w.length = n →
      wordProbability M w = wordProbability N w := by
  exact IndependentSwitching.block_law M N n hsize

theorem block_identification {S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (hN : Nonsingular N) (he : Separated M) (hf : Separated N)
    (n : ℕ) (hsize : Fintype.card S + Fintype.card T ≤ n+1) :
    (∀ w : List A, w.length = n → wordProbability M w = wordProbability N w) ↔
      ∃ e : S ≃ T, (∀ i a, M.emission i a = N.emission (e i) a) ∧
        (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  exact IndependentSwitching.block_identification M N hM hN he hf n hsize

theorem minimal_order {S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T] [DecidableEq S] [DecidableEq T]
    (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (he : Separated M) (h : SameWordLaw M N) :
    Fintype.card S ≤ Fintype.card T := by
  exact IndependentSwitching.minimal_order M N hM he h

theorem bounded_competitor {S T A : Type*} [Fintype S] [Fintype T] [Fintype A] [Nonempty S] [Nonempty T] [DecidableEq S] [DecidableEq T]
    (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (he : Separated M) (n : ℕ)
    (hsize : Fintype.card T ≤ Fintype.card S) (hbound : 2 * Fintype.card S ≤ n + 1) :
    (∀ w : List A, w.length = n → wordProbability M w = wordProbability N w) ↔
      ∃ e : S ≃ T, (∀ i a, M.emission i a = N.emission (e i) a) ∧
        (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  exact IndependentSwitching.bounded_competitor M N hM he n hsize hbound

theorem inverseSwitchingKernel_mul (ps : List ℝ) (hp : NoFairRates ps) :
    inverseSwitchingKernel ps * switchingKernel ps = 1 := by
  exact IndependentSwitching.inverseSwitchingKernel_mul ps hp

theorem switchingKernel_injective_iff (ps : List ℝ) :
    Function.Injective (switchingKernel ps).mulVec ↔ NoFairRates ps := by
  exact IndependentSwitching.switchingKernel_injective_iff ps

theorem independent_switching_identifiable {A : Type*} [Fintype A]
    (ps qs : List ℝ)
    (M : Model (Bits ps.length) A) (N : Model (Bits qs.length) A)
    (hM : M.transition = switchingKernel ps) (hN : N.transition = switchingKernel qs)
    (hp : NoFairRates ps) (hq : NoFairRates qs)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ps.length = qs.length ∧ ∃ e : Bits ps.length ≃ Bits qs.length,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, switchingKernel ps i j = switchingKernel qs (e i) (e j)) := by
  exact IndependentSwitching.independent_switching_identifiable ps qs M N hM hN hp hq hEM hEN hLaw

theorem fresh_coordinate_lumping {S F A : Type*} [Fintype S] [Fintype F] [Fintype A]
    [Nonempty F]
    (M : Model (S × F) A) (N : Model S A)
    (hP : ∀ s f t g, M.transition (s,f) (t,g) =
      N.transition s t * uniformWeight F)
    (hE : ∀ s a, N.emission s a = uniformWeight F * ∑ f, M.emission (s,f) a) :
    SameWordLaw M N := by
  exact IndependentSwitching.fresh_coordinate_lumping M N hP hE

theorem quotient_law {F G A : Type*} [Fintype F] [Fintype G] [Fintype A] [Nonempty F] [Nonempty G]
    (ps qs : List ℝ)
    (M : Model (Bits ps.length × F) A) (N : Model (Bits qs.length × G) A)
    (hP : productRows M (switchingKernel ps)) (hQ : productRows N (switchingKernel qs))
    (hp : NoFairRates ps) (hq : NoFairRates qs) (hm : distinguishable M) (hn : distinguishable N)
    (n : ℕ) (hsize : 2^ps.length + 2^qs.length ≤ n+1) :
    (∀ w : List A, w.length = n → wordProbability M w = wordProbability N w) ↔
    ps.length = qs.length ∧ ∃ e : Bits ps.length ≃ Bits qs.length,
      (∀ i a, averagedRows M i a = averagedRows N (e i) a) ∧
      (∀ i j, switchingKernel ps i j = switchingKernel qs (e i) (e j)) := by
  exact IndependentSwitching.quotient_law ps qs M N hP hQ hp hq hm hn n hsize

theorem binary_fair_fibre (a b c d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    SameWordLaw (binaryModel (1/2) a b (by norm_num) ha hb)
      (binaryModel (1/2) c d (by norm_num) hc hd) ↔ a + b = c + d := by
  exact IndependentSwitching.binary_fair_fibre a b c d ha hb hc hd

theorem binary_fibre_interval (s a : ℝ) :
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ s-a ∧ s-a ≤ 1) ↔
      max 0 (s-1) ≤ a ∧ a ≤ min 1 s := by
  exact IndependentSwitching.binary_fibre_interval s a

theorem fair_examples_same_word_law : SameWordLaw fairExample₁ fairExample₂ := by
  exact IndependentSwitching.fair_examples_same_word_law

theorem fair_examples_separated : Separated fairExample₁ ∧ Separated fairExample₂ := by
  exact IndependentSwitching.fair_examples_separated

theorem fair_examples_not_emission_isomorphic :
    ¬ ∃ e : Bool ≃ Bool, ∀ i a, fairExample₁.emission i a = fairExample₂.emission (e i) a := by
  exact IndependentSwitching.fair_examples_not_emission_isomorphic

theorem pair_law_contrast {X : Type*} [DecidableEq X] {A : Type*} [Fintype A] [DecidableEq A]
    (μ : ℝ) (w : List (Peel X)) (x y : X) (a : A) :
    (Fintype.card A : ℝ) ^ 2 * pairLaw μ w x y a a - 1 =
      ((Fintype.card A : ℝ) - 1) * pairSignal (1 - Fintype.card A * μ) w x y := by
  exact IndependentSwitching.pair_law_contrast μ w x y a

theorem ordered_history_unique {X : Type*} [DecidableEq X]
    (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (hw : orderedHistory pick S w) (hv : orderedHistory pick S v)
    (hh : sameSignals S (1 / 2) w v) (hd : sameSignals S 2 w v) : w = v := by
  exact IndependentSwitching.ordered_history_unique pick S w v hw hv hh hd

theorem unknown_fidelity {X : Type*} [DecidableEq X]
    (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (z q : ℝ)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ []) (hz : 0 < z) (hz' : z < 1) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ f : ℝ → ℝ,
      resolutionMean w (fun d => f (z ^ d x y)) =
      resolutionMean v (fun d => f (q ^ d x y))) :
    z = q ∧ w = v := by
  exact IndependentSwitching.unknown_fidelity pick S w v z q ow ov hw hv hz hz' hq hq' h

theorem power_solution {S T : Type*} [Fintype S] [Fintype T] {n b : ℕ}
    (a : ℕ) (d : S → ℕ) (e : T → ℕ)
    (hb : 0 < b) (hn : b ≤ n) (he : ∀ t, b + e t ≤ n) {x y : ℝ}
    (hi : x^a = pathValue e y) (hj : y^b = pathValue d x) :
    (eliminationMatrix a b n d e).det.eval x = 0 := by
  exact IndependentSwitching.power_solution a d e hb hn he hi hj

theorem nonconstant_elimination {S T : Type*} [Fintype S] [Fintype T] {n b : ℕ} [Nonempty S] [Nonempty T]
    (a : ℕ) (d : S → ℕ) (e : T → ℕ)
    (hb : 0 < b) (hen : ∀ t, b + e t ≤ n) {x y : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (hi : x^a = pathValue e y) (hj : y^b = pathValue d x)
    (hne : ¬ ∃ c, ∀ t, e t = c) :
    (eliminationMatrix a b n d e).det ≠ 0 := by
  exact IndependentSwitching.nonconstant_elimination a d e hb hen hx hx1 hy hy1 hi hj hne

theorem exception_certificate {S T I : Type*} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] (F : I → S → ℕ) (G : I → T → ℕ) (i j : I) {a b : ℕ}
    (hb : 0 < b) (hi : ∀ s, F i s = a)
    (hj : ∀ t, G j t = b) (he : ∀ t, 0 < G i t) (hcal : calibrates F G) :
    ∃ (r : ℕ) (P : Polynomial ℝ), 0 < r ∧ P ≠ 0 ∧
      (∃ Q : Polynomial ℚ, Polynomial.map (algebraMap ℚ ℝ) Q = P) ∧
      ∀ x y : ℝ, matchPairs F G x y → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = t^r ∧ P.eval t = 0 := by
  exact IndependentSwitching.exception_certificate F G i j hb hi hj he hcal

theorem algebraic_exceptions {S T I : Type*} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] (F : I → S → ℕ) (G : I → T → ℕ) (i j : I) {a b : ℕ}
    (hb : 0 < b) (hi : ∀ s, F i s = a)
    (hj : ∀ t, G j t = b) (he : ∀ t, 0 < G i t) (hcal : calibrates F G) :
    {x : ℝ | ∃ y, matchPairs F G x y}.Finite ∧
      ∀ x y : ℝ, matchPairs F G x y → IsAlgebraic ℚ x := by
  exact IndependentSwitching.algebraic_exceptions F G i j hb hi hj he hcal

theorem joint_mutation {X : Type*} [DecidableEq X] {A : Type*} [Fintype A] [DecidableEq A]
    [Finite X] (pick : Set (X × X) → X × X) (S : Set X) (n : ℕ)
    (a : A) (hk : 1 < Fintype.card A) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧ ∀ μ ν : ℝ,
      0 < μ → 0 < 1 - Fintype.card A * μ → 0 < ν → 0 < 1 - Fintype.card A * ν →
      1 - Fintype.card A * μ ∉ E → ∀ w v : List (Peel X),
      w.length ≤ n → v.length ≤ n → orderedHistory pick S w → orderedHistory pick S v →
      w ≠ [] → v ≠ [] → anchored S w → anchored S v →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairLaw μ w x y a a = pairLaw ν v x y a a) →
      μ = ν ∧ w = v := by
  exact IndependentSwitching.joint_mutation pick S n a hk

theorem landmark_rates {X A I : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype I] [LinearOrder I]
    (p q : I → ℝ) (P : (I → Bool) → FiniteLaw (X → A))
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

theorem fixed_fibre {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (θ φ : Parameters D) (h : adjacentLaw D θ = adjacentLaw D φ) (hk' : θ.1 = φ.1) :
    θ = φ := by
  exact IndependentSwitching.fixed_fibre hk D θ φ h hk'

theorem finite_fibre {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    [Finite K] (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (B : (X → A) → (X → A) → ℝ) :
    {θ : Parameters D | adjacentLaw D θ = B}.Finite := by
  exact IndependentSwitching.finite_fibre hk D B

theorem generic_parameters {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (n : ℕ) (hd : familyValid D pick n) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧
      ∀ θ φ : Parameters D, 1 - Fintype.card A * θ.2.1.val ∉ E →
        adjacentLaw D θ = adjacentLaw D φ → θ = φ := by
  exact IndependentSwitching.generic_parameters hk D pick n hd

theorem family_block_law {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (D : K → Channel S a) (θ φ : Parameters D) (n : ℕ)
    (hb : 2 ^ (D θ.1).r + 2 ^ (D φ.1).r ≤ n + 1) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ↔
    ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w := by
  exact IndependentSwitching.family_block_law D θ φ n hb

theorem family_identification {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2)
    (hq : (D φ.1).r ≤ (D θ.1).r ∨ ∀ i, φ.2.2.val i ≠ 1/2)
    (n : ℕ) (hb : 2 ^ (D θ.1).r + 2 ^ (D φ.1).r ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    θ = φ := by
  exact IndependentSwitching.family_identification hk D pick m hd θ φ hp hq n hb h

theorem persistent_model {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ : Parameters D) :
    ∃ M : Model (Persistent θ.2.2 → Bool) (X → A),
      M.emission = conditioned (D θ.1) θ.2.1 θ.2.2 ∧
      M.transition = (fun x t => cubeTransition (fun i : Persistent θ.2.2 => θ.2.2.val i) x t) ∧
      SameWordLaw (familyModel D θ) M ∧ Nonsingular M ∧ Separated M := by
  exact IndependentSwitching.persistent_model hk D θ

theorem persistent_equivalence {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (θ φ : Parameters D) (n : ℕ)
    (hb : 2 ^ Fintype.card (Persistent θ.2.2) + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1) :
    (∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) ↔
    Fintype.card (Persistent θ.2.2) = Fintype.card (Persistent φ.2.2) ∧
      ∃ e : (Persistent θ.2.2 → Bool) ≃ (Persistent φ.2.2 → Bool),
        (∀ b s, conditioned (D θ.1) θ.2.1 θ.2.2 b s =
          conditioned (D φ.1) φ.2.1 φ.2.2 (e b) s) ∧
        (∀ b c, cubeTransition (fun i : Persistent θ.2.2 => θ.2.2.val i) b c =
          cubeTransition (fun i : Persistent φ.2.2 => φ.2.2.val i) (e b) (e c)) := by
  exact IndependentSwitching.persistent_equivalence hk D θ φ n hb

theorem pure_comparison {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ φ : Parameters D)
    (hp : ∀ i, θ.2.2.val i ≠ 1/2) (n : ℕ)
    (hb : 2 ^ (D θ.1).r + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ∧
      ∃ e : (Fin (D θ.1).r → Bool) ≃ (Persistent φ.2.2 → Bool),
        ∀ b, ((D θ.1).emission θ.2.1 b).mass = conditioned (D φ.1) φ.2.1 φ.2.2 (e b) := by
  exact IndependentSwitching.pure_comparison hk D θ φ hp n hb h

theorem tripod_identity {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}
    (hk : 2 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (hl : tripodLaw C μ) (b : Fin C.r → Bool) (T : Triple S) :
    tripodScore a T (C.emission μ b).mass ^ 2 =
      pairScore a T.xy (C.emission μ b).mass * pairScore a T.yz (C.emission μ b).mass *
        pairScore a T.xz (C.emission μ b).mass := by
  exact IndependentSwitching.tripod_identity hk C μ hl b T

theorem fresh_tripod {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}
    (hk : 2 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (hl : tripodLaw C μ) (ho : oppositePaths C) (p : Switches C.r)
    (hf : ∃ i, p.val i = 1/2) (x : Persistent p → Bool) :
    ∃ T : Triple S, tripodScore a T (conditioned C μ p x) ^ 2 <
      pairScore a T.xy (conditioned C μ p x) * pairScore a T.yz (conditioned C μ p x) *
        pairScore a T.xz (conditioned C μ p x) := by
  exact IndependentSwitching.fresh_tripod hk C μ hl ho p hf x

theorem tripod_identification {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 2 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2)
    (ht : tripodLaw (D θ.1) θ.2.1) (hu : tripodLaw (D φ.1) φ.2.1)
    (ho : oppositePaths (D φ.1)) (n : ℕ)
    (hb : 2 ^ (D θ.1).r + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    θ = φ := by
  exact IndependentSwitching.tripod_identification hk D pick m hd θ φ hp ht hu ho n hb h

theorem local_obstruction {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}
    (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (p : Switches B.r) (pick : Set (X × X) → X × X)
    (hw : C.history ≠ []) (ho : orderedHistory pick S C.history)
    (hs : shortSwing B p) (hp : localPeel B p)
    (e : (Fin C.r → Bool) ≃ (Persistent p → Bool))
    (he : ∀ b, (C.emission μ b).mass = conditioned B ν p (e b)) :
    False := by
  exact IndependentSwitching.local_obstruction hk C B μ ν p pick hw ho hs hp e he

theorem quartet_identity {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X}
    (a : A) (Q : Quartet S) (P : (X → A) → ℝ)
    (h : quartetPaths a Q P) :
    quartetScore a Q P = pairScore a Q.xz P * pairScore a Q.yw P + |crossDifference a Q P| := by
  exact IndependentSwitching.quartet_identity a Q P h

theorem crossing_quartet {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X}
    (a : A) (P : (X → A) → ℝ) (h : crossing (S := S) a P) :
    ∃ Q : Quartet S, pairScore a Q.xz P * pairScore a Q.yw P + |crossDifference a Q P| <
      quartetScore a Q P := by
  exact IndependentSwitching.crossing_quartet a P h

theorem spin_collapse (u v w r : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (hr : 0 < r) (hr' : r < 1) (hv : 0 < v) (hv' : v ≤ r^2) :
    0 < u*r ∧ u*r < 1 ∧ 0 < w*r ∧ w*r < 1 ∧
    0 < v * (1+r^2)/(2*r) ∧ v * (1+r^2)/(2*r) < 1 ∧
    ∀ x y z, (spinStar u v (w*r^2) x y z + spinStar (u*r^2) v w x y z)/2 =
      spinStar (u*r) (v*(1+r^2)/(2*r)) (w*r) x y z := by
  exact IndependentSwitching.spin_collapse u v w r hu hu' hw hw' hr hr' hv hv'

theorem binary_identification {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : Fintype.card A = 2) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2)
    (ht : quartetLaw (D θ.1) θ.2.1) (hu : binaryGeometry (D φ.1) φ.2.1 φ.2.2)
    (n : ℕ) (hb : 2 ^ (D θ.1).r + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    θ = φ := by
  exact IndependentSwitching.binary_identification hk D pick m hd θ φ hp ht hu n hb h

theorem walsh_orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → Bool) :
    ∑ x, walsh a x * walsh b x =
      if a = b then (2:ℝ) ^ Fintype.card I else 0 := by
  exact IndependentSwitching.walsh_orthogonal a b

theorem walsh_eigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (a x : I → Bool) :
    ∑ y, cubeTransition p x y * walsh a y = biasProduct p a * walsh a x := by
  exact IndependentSwitching.walsh_eigenvalue p a x

theorem walsh_equivalence {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : I → ℝ) (q : J → ℝ) (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔ spectralMatch p q e := by
  exact IndependentSwitching.walsh_equivalence p q e

theorem rate_coordinate (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hp : p ≠ 1/2) :
    0 ≤ switchCost p ∧ (switchCost p = 0 ↔ p = 0 ∨ p = 1) ∧
    (0 < switchCost p ↔ 0 < p ∧ p < 1) ∧
    costRate (decide (1/2 < p)) (switchCost p) = p := by
  exact IndependentSwitching.rate_coordinate p h₀ h₁ hp

theorem cost_coordinate (b : Bool) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ costRate b t ∧ costRate b t ≤ 1 ∧ costRate b t ≠ 1/2 ∧
    decide (1/2 < costRate b t) = b ∧ switchCost (costRate b t) = t := by
  exact IndependentSwitching.cost_coordinate b t ht

theorem signed_product {I : Type*} [Fintype I]
    (p : I → ℝ) (hp : ∀ i, p i ≠ 1/2) (u : I → Bool) :
    biasProduct p u = (-1:ℝ) ^ switchParity p u * Real.exp (-costSum p u) := by
  exact IndependentSwitching.signed_product p hp u

theorem rate_equations {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, p i ≠ 1/2)
    (hq : ∀ j, q j ≠ 1/2) (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔ rateEquations p q e := by
  exact IndependentSwitching.rate_equations p q hp hq e

theorem row_matching {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}
    (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (p : Switches C.r) (q : Switches B.r) :
    Set.range (maskedRow C μ (freshSet p)) = Set.range (maskedRow B ν (freshSet q)) ↔
    ∃! e, matchRows C B μ ν p q e := by
  exact IndependentSwitching.row_matching hk C B μ ν p q

theorem collision_test {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ φ : Parameters D) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ↔
      ∃ e, matchRows (D θ.1) (D φ.1) θ.2.1 φ.2.1 θ.2.2 φ.2.2 e ∧
        rateEquations (retainedRate θ.2.2) (retainedRate φ.2.2) e := by
  exact IndependentSwitching.collision_test hk D θ φ

theorem frozen_equivalence {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (k l : K) (μ ν : Mutation A) (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r)) :
    Set.range (maskedRow (D k) μ U) = Set.range (maskedRow (D l) ν V) ↔
    SameWordLaw (familyModel D ⟨k,μ,frozen U⟩) (familyModel D ⟨l,ν,frozen V⟩) := by
  exact IndependentSwitching.frozen_equivalence hk D k l μ ν U V

theorem collision_exists {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (k l : K) (μ ν : Mutation A) (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r)) :
    (∃ (p : Switches (D k).r) (q : Switches (D l).r), freshSet p = U ∧ freshSet q = V ∧
        SameWordLaw (familyModel D ⟨k,μ,p⟩) (familyModel D ⟨l,ν,q⟩)) ↔
    Set.range (maskedRow (D k) μ U) = Set.range (maskedRow (D l) ν V) := by
  exact IndependentSwitching.collision_exists hk D k l μ ν U V

theorem prescribed_matching {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A}
    (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (U : Set (Fin C.r)) (V : Set (Fin B.r)) :
    Set.range (maskedRow C μ U) = Set.range (maskedRow B ν V) ↔
    ∃! e, labelledMatch C B μ ν U V e := by
  exact IndependentSwitching.prescribed_matching hk C B μ ν U V

theorem prescribed_rates {r : ℕ}
    (U : Set (Fin r)) (b : Kept U → Bool) (t : Kept U → ℝ)
    (ht : ∀ i, 0 ≤ t i) : ∃! p : Switches r, rateData U b t p := by
  exact IndependentSwitching.prescribed_rates U b t ht

theorem rate_data_exists {r : ℕ}
    (U : Set (Fin r)) (p : Switches r) (h : freshSet p = U) :
    ∃ (b : Kept U → Bool) (t : Kept U → ℝ), (∀ i, 0 ≤ t i) ∧ rateData U b t p := by
  exact IndependentSwitching.rate_data_exists U p h

theorem collision_locus {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (k l : K) (μ ν : Mutation A) (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r))
    (e : (Kept U → Bool) ≃ (Kept V → Bool)) (he : labelledMatch (D k) (D l) μ ν U V e)
    (b : Kept U → Bool) (t : Kept U → ℝ) (c : Kept V → Bool) (s : Kept V → ℝ)
    (p : Switches (D k).r) (q : Switches (D l).r)
    (hp : rateData U b t p) (hq : rateData V c s q) :
    SameWordLaw (familyModel D ⟨k,μ,p⟩) (familyModel D ⟨l,ν,q⟩) ↔
      homogeneousSystem b t c s e := by
  exact IndependentSwitching.collision_locus hk D k l μ ν U V e he b t c s p q hp hq

theorem collision_candidates {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧
      ∀ θ φ : Parameters D, θ ≠ φ →
        SameWordLaw (familyModel D θ) (familyModel D φ) →
        θ.1 ≠ φ.1 ∧ fidelity θ.2.1 ∈ E ∧ fidelity φ.2.1 ∈ E := by
  exact IndependentSwitching.collision_candidates hk D pick m hd

theorem matched_candidates {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {S : Set X} {a : A} {K : Type*}
    (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧
      ∀ (k l : K), k ≠ l → ∀ (μ ν : Mutation A)
        (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r)),
        Set.range (maskedRow (D k) μ U) = Set.range (maskedRow (D l) ν V) →
        fidelity μ ∈ E ∧ fidelity ν ∈ E := by
  exact IndependentSwitching.matched_candidates hk D pick m hd

end IndependentSwitchingChallenge
