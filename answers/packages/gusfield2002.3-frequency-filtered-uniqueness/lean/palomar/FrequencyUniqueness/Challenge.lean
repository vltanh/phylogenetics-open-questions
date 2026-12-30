module

public import FrequencyUniqueness.Defs
public import FrequencyUniqueness.SamplingDefs
public import FrequencyUniqueness.EpochDefs
public import FrequencyUniqueness.ClockDefs

@[expose] public section

namespace FrequencyUniquenessChallenge
open FrequencyUniqueness Finset Filter Topology MeasureTheory
open Real (log)
attribute [local instance] Classical.propDecidable

theorem minimal_cover {X : Type*} [Fintype X] [DecidableEq X] (F : Finset (Finset X)) {A : Finset X}
    (hA : A ∈ F) :
    ∃ B, IsMinimalShore F B ∧ B ⊆ A := by
  sorry

theorem disjoint_witnesses {X : Type*} [Fintype X] [DecidableEq X] (F : Finset (Finset X))
    (hcomp : SplitCompatible F) (hclosed : ComplementClosed F)
    {A B : Finset X} (hA : IsMinimalShore F A) (hB : IsMinimalShore F B)
    (hne : A ≠ B) : Disjoint A B := by
  sorry

theorem witness_budget {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] (H : X → C → Bool)
    (hH : Compatible H)
    (s : ℕ) (hbal : Balanced H s) :
    s * (minimalShoreFamily (shores H)).card ≤ Fintype.card X := by
  sorry

theorem homozygote_uniqueness {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) (hh : BothHomozygotes H) : UniquePhase H := by
  sorry

theorem witness_certificate {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (hhit : ∀ A ∈ minimalShoreFamily (shores H), Hit A) : UniquePhase H := by
  sorry

theorem fixed_shore_probability {n : ℕ} (A : Finset (Copy n)) :
    probability (badShore A) = noHitProbability n A.card := by
  sorry

theorem no_hit_probability_le {n : ℕ} (A : Finset (Copy n)) (s : ℕ) (hs : s ≤ A.card) :
    probability (badShore A) ≤ noHitProbability n s := by
  sorry

theorem fixed_shore_product (n s : ℕ) (hs : s ≤ n) :
    (noHitProbability n s : ℝ) =
      ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (2 * (n : ℝ) - i)) := by
  sorry

theorem fixed_shore_exponential (n s : ℕ) (hn : 0 < n) :
    (noHitProbability n s : ℝ) ≤
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) := by
  sorry

theorem data_dependent_bound {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) :
    probability (badPhase H) ≤
      ∑ A ∈ minimalShoreFamily (shores H), noHitProbability n A.card := by
  sorry

theorem uniform_frequency_bound {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) :
    probability (badPhase H) ≤ ((2 * n / s : ℕ) : ℚ) * noHitProbability n s := by
  sorry

theorem rooted_implies_compatible {X C : Type*} (H : X → C → Bool)
    (h : RootCompatible H) : Compatible H := by
  sorry

theorem unique_rooted {n m : ℕ} (H : Matrix n m) (h : UniquePhase H) : RootUnique H := by
  sorry

theorem rooted_failure_subset {n m : ℕ} (H : Matrix n m) : badRoot H ⊆ badPhase H := by
  sorry

theorem rooted_filtered {n m : ℕ} (H : Matrix n m) (h : RootCompatible H)
    (s : ℕ) (hs : 0 < s) (hb : Balanced H s) :
    probability (badRoot H) ≤ ((2*n/s : ℕ) : ℚ) * noHitProbability n s := by
  sorry

theorem exponential_frequency_bound {n m : ℕ} (H : Matrix n m)
    (hn : 0 < n) (hH : Compatible H) (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) :
    (probability (badPhase H) : ℝ) ≤ ((2 * n / s : ℕ) : ℝ) *
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) := by
  sorry

theorem balanced_rate {n m : ℕ} (H : Matrix n m) (hn : 0 < n) (hH : Compatible H)
    (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) (ρ : ℝ) (hρ : 0 < ρ)
    (frac : 2*ρ*n ≤ (s : ℝ)) (size : 1 ≤ ρ*n) :
    (probability (badPhase H) : ℝ) ≤ (1/ρ) * Real.exp (-(ρ^2/2)*n) := by
  sorry

theorem balanced_limit (m s : ℕ → ℕ) (H : ∀ n, Matrix n (m n)) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ᶠ n in atTop, Compatible (H n) ∧ 0 < s n ∧ Balanced (H n) (s n) ∧
      2*ρ*n ≤ (s n : ℝ)) :
    Tendsto (fun n => (probability (badPhase (H n)) : ℝ)) atTop (𝓝 0) := by
  sorry

theorem relocate_compatible {X C : Type*} [DecidableEq X] [DecidableEq C]
    (H : X → C → Bool) (hH : Compatible H) (c : C) (v : X) :
    Compatible (relocate H c v) := by
  sorry

theorem private_mutation_obstruction {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (i : Fin n) (c d : Fin m) (hcd : c ≠ d)
    (hc : PrivateAt H c (i, false)) (hd : PrivateAt H d (i, true)) :
    ¬UniquePhase H := by
  sorry

theorem relocate_rooted {X C : Type*} [DecidableEq X] [DecidableEq C]
    (H : X → C → Bool) (hH : RootCompatible H) (c : C) (v : X) :
    RootCompatible (relocate H c v) := by
  sorry

theorem private_separation {n m : ℕ} (H : Matrix n m) (hH : RootCompatible H)
    (i : Fin n) (c d : Fin m) (hcd : c ≠ d)
    (hc : PrivateAt H c (i, false)) (hd : H (i,false) d ≠ H (i,true) d) :
    ¬RootUnique H := by
  sorry

theorem clade_compatibility {n m : ℕ} {t : Lengths n} (ht : RootedLengths t)
    (w : Sites n m) (hw : ∀ i, 0 < t (w i)) : RootCompatible (hap w) := by
  sorry

theorem pendant_delay {n : ℕ} {t : Lengths n} (ht : RootedLengths t)
    (i : Fin n) : ∃ y, (i,false) ≠ y ∧ delay t (i,false) y = t {(i,false)} := by
  sorry

theorem sum_weights {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (k : ℕ) :
    ∑ w : Sites n k, weight t w = 1 := by
  sorry

theorem miss_formula {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    miss t P k = (1 - mass t P / treeLength t)^k := by
  sorry

theorem miss_nonneg {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    0 ≤ miss t P k := by
  sorry

theorem miss_le_one {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    miss t P k ≤ 1 := by
  sorry

theorem miss_bound {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (P : Clade n → Prop) (k : ℕ) :
    miss t P k * k * mass t P ≤ treeLength t := by
  sorry

theorem marked_mass {n : ℕ} (t : Lengths n) (δ : ℝ) :
    (good t δ).card * (δ/(2*n)) ≤ mass t (marked t δ) := by
  sorry

theorem success_range {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (a b : ℕ) :
    0 ≤ success t a b ∧ success t a b ≤ 1 := by
  sorry

theorem block_bound {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (a b : ℕ) (hb : 0 < b) (δ : ℝ)
    (hδ : 0 < δ) :
    success t a b ≤ miss t (marked t δ) a + treeLength t / (b * δ) := by
  sorry

theorem good_deficit {n : ℕ} (t : Lengths n) (δ : ℝ) :
    (n : ℝ) ≤ (good t δ).card + ∑ i, penalty t δ i := by
  sorry

theorem tree_bound {n : ℕ} {t : Lengths n} (ht : RootedLengths t) (hn : 0 < n) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) :
    success t a b ≤ (∑ i, penalty t δ i) / n + 3 * treeLength t / (a * δ) := by
  sorry

theorem clock_marginals {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Lengths n} {clock : Fin (2*n-1) → Ω → ℝ}
    (h : KingmanClocks μ T clock) : KingmanMarginals μ T := by
  sorry

theorem pair_short {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Lengths n}
    (h : KingmanMarginals μ T) (x y : Copy n) (hne : x ≠ y)
    (δ : ℝ) (hδ : 0 < δ) :
    (∫ ω, short (delay (T ω) x y) δ ∂μ) ≤ δ := by
  sorry

theorem external_short {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Lengths n}
    [IsProbabilityMeasure μ] (h : KingmanMarginals μ T) (i : Fin n) (δ : ℝ) (hδ : 0 < δ) :
    (∫ ω, short (T ω {(i,false)}) (δ/(2*n)) ∂μ) ≤ δ := by
  sorry

theorem mean_penalty {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Lengths n}
    [IsProbabilityMeasure μ] (h : KingmanMarginals μ T) (i : Fin n) (δ : ℝ) (hδ : 0 < δ) :
    (∫ ω, penalty (T ω) δ i ∂μ) ≤ 2*δ := by
  sorry

theorem kingman_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Lengths n}
    [IsProbabilityMeasure μ] (h : KingmanMarginals μ T) (hn : 0 < n) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ uniqueness μ T a b ∧
    uniqueness μ T a b ≤ 2*δ + 6 * (harmonic (2*n-1) : ℝ) / (a*δ) := by
  sorry

theorem kingman_sqrt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Lengths n}
    [IsProbabilityMeasure μ] (h : KingmanMarginals μ T) (hn : 0 < n) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ uniqueness μ T a b ∧
    uniqueness μ T a b ≤ 4 * Real.sqrt (3*(1 + Real.log (2*n-1 : ℕ)) / a) := by
  sorry

theorem subexponential_nonunique (n a b : ℕ → ℕ)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (T : ∀ k, Ω k → Lengths (n k))
    (h : ∀ᶠ k in atTop, 0 < n k ∧ 0 < a k ∧ a k ≤ b k ∧ KingmanMarginals (μ k) (T k))
    (small : Tendsto (fun k => (1 + log (2*n k-1 : ℕ)) / a k) atTop (𝓝 0)) :
    Tendsto (fun k => uniqueness (μ k) (T k) (a k) (b k)) atTop (𝓝 0) := by
  sorry

theorem quadratic_scale :
    (∀ k : ℕ, 0 < k → (2*k : ℝ)*log (2*k) < ((2*k)^2 : ℕ)) ∧
    Tendsto (fun k : ℕ => (2*k : ℝ) * log (2*k) / ((2*k)^2 : ℕ)) atTop (𝓝 0) := by
  sorry

theorem quadratic_small (cut : ℕ) (hc : cut ≤ 2) :
    Tendsto (fun k : ℕ => (1 + log (2*(2*k)^2-cut : ℕ)) / k) atTop (𝓝 0) := by
  sorry

theorem quadratic_nonunique {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (T : ∀ k, Ω k → Lengths ((2*k)^2))
    (h : ∀ k, 0 < k → KingmanMarginals (μ k) (T k)) :
    Tendsto (fun k => uniqueness (μ k) (T k) k k) atTop (𝓝 0) := by
  sorry

theorem kingman_counterexample {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (T : ∀ k, Ω k → Lengths ((2*k)^2))
    (clock : ∀ k, Fin (2*(2*k)^2-1) → Ω k → ℝ)
    (h : ∀ k, 0 < k → KingmanClocks (μ k) (T k) (clock k)) :
    Tendsto (fun k : ℕ => (2*k : ℝ) * Real.log (2*k) / ((2*k)^2 : ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun k => uniqueness (μ k) (T k) k k) atTop (𝓝 0) := by
  sorry

theorem solo_eq (N k : ℕ) (hk : 2 ≤ k) (h : k ≤ N) :
    solo N k = (k : ℝ)*(k-1) / ((N : ℝ)*(N-1)) := by
  sorry

theorem apart_eq (k : ℕ) (hk : 2 ≤ k) :
    apart k = ((k:ℝ)+1)/(3*(k-1)) := by
  sorry

theorem epoch_marginal {n m : ℕ} (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 2*n)
    {P : Matrix n m → ℝ} (h : EpochTrace k P) : EpochMarginal k P := by
  sorry

theorem epoch_bound {n m : ℕ} (hn : 2 ≤ n) (k : ℕ) (hlo : n < k) (hhi : k ≤ 2*n)
    {P : Matrix n m → ℝ} (h : MatrixLaw P) (e : EpochMarginal k P) :
    1/12 ≤ ((k:ℝ)+1)/(6*(2*n-1)) ∧ ((k:ℝ)+1)/(6*(2*n-1)) ≤ ambiguity P := by
  sorry

theorem mixture (θ r : ℝ) (hθ : 0 < θ) (hr : 0 < r) (j : ℕ) :
    epochProbability θ r j = r/(r+θ) * (θ/(r+θ))^j := by
  sorry

theorem tilt {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} {z : Counts N} (hz : z ∈ box N m) :
    likelihood θ m z = normalizer θ N m * score θ z := by
  sorry

theorem likelihood_ratio {n m : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (P : Counts (2*n-2) → Matrix n m → ℝ) :
    poissonFailure θ P = conditionedFailure θ P := by
  sorry

theorem partition_pos {θ : ℝ} (hθ : 0 < θ) (N m : ℕ) : 0 < partitionSum N m θ := by
  sorry

theorem allocation_mean {θ : ℝ} (hθ : 0 < θ) (N m : ℕ) :
    (∑ z ∈ box N m, (loadSites z : ℝ) * score θ z) ≤
      (θ+1) * (harmonic N : ℝ) * partitionSum N m θ := by
  sorry

theorem active_bound {n m : ℕ} {θ : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hθ : 0 < θ) :
    (1 - 2*(θ+1)*(harmonic (2*n-2) : ℝ)/m) * partitionSum (2*n-2) m θ ≤
      3 * activeMass n m θ := by
  sorry

theorem conditioned_bound {n m : ℕ} {θ : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hθ : 0 < θ)
    (P : Counts (2*n-2) → Matrix n m → ℝ)
    (h : ∀ z ∈ box (2*n-2) m, MatrixLaw (P z))
    (e : ∀ z ∈ box (2*n-2) m, eligible n m z →
      ∃ k, n < k ∧ k ≤ 2*n ∧ EpochMarginal k (P z)) :
    (1 - 2*(θ+1)*(harmonic (2*n-2) : ℝ)/m) / 36 ≤ conditionedFailure θ P := by
  sorry

theorem conditioned_quadratic (θ : ℝ) (hθ : 0 < θ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Counts (2*(2*k)^2-2) → Matrix ((2*k)^2) (2*k) → ℝ,
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), MatrixLaw (P z)) →
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), eligible ((2*k)^2) (2*k) z →
        ∃ j, (2*k)^2 < j ∧ j ≤ 2*(2*k)^2 ∧ EpochMarginal j (P z)) →
      1/36 - ε ≤ conditionedFailure θ P := by
  sorry

theorem poisson_counterexample (θ : ℝ) (hθ : 0 < θ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Counts (2*(2*k)^2-2) → Matrix ((2*k)^2) (2*k) → ℝ,
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), MatrixLaw (P z)) →
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), eligible ((2*k)^2) (2*k) z →
        ∃ j, (2*k)^2 < j ∧ j ≤ 2*(2*k)^2 ∧ EpochTrace j (P z)) →
      1/36 - ε ≤ poissonFailure θ P := by
  sorry

end FrequencyUniquenessChallenge
