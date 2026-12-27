module

public import AggregateSplits

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Classical ENNReal NNReal Topology
open AggregateSplits

namespace AggregateSplitsTarget

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem null_envelope {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (hc : DistinctCompletions family)
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law] (t : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob law {z | t < aggregate family (fun e => μ e + z e)} = r} =
      sSup {r | ∃ S ∈ family, prob law {z | t < offEnergy z S} = r} := by
  exact AggregateSplits.null_envelope family hne hc law t

theorem gaussian_mixture (q : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    prob (positiveSquareLaw q) A =
      ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) / (2 : ℝ)^q * prob (chiSquare j) A := by
  exact AggregateSplits.gaussian_mixture q A hA

theorem weighted_interval_dp (weights table : ℕ → ℕ → ℝ) (n i j : ℕ)
    (hB : BellmanMax weights table n) (hij : i < j) (hjn : j < n) :
    (∀ S, IntervalTriangulation i j S → ∑ e ∈ S, weights e.1 e.2 ≤ table i j) ∧
    (∃ S, IntervalTriangulation i j S ∧ ∑ e ∈ S, weights e.1 e.2 = table i j) := by
  exact AggregateSplits.weighted_interval_dp weights table n i j hB hij hjn

theorem aggregate_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (n : ℕ) (hn : 4 ≤ n)
    (hd : Fintype.card E = diagonalCount n) (huniform : UniformCard family (n - 3))
    (hcount : family.card ≤ 4^n) (μ : E → ℝ) (hμ : ∀ e, 0 ≤ μ e ∧ μ e ≤ 1)
    (α t : ℝ) (hα : 0 < α ∧ α < 1 / 2) (ht : 0 < t)
    (calibrated : prob (positiveSquareLaw (excludedCount n)) (Set.Ioi t) = α)
    (slack : 0 < powerSlack n α μ) :
    1 - Real.exp (-(5 / 2) * (1 - Real.log 2) * (n : ℝ)) -
      32 * (Fintype.card E : ℝ) / (powerSlack n α μ)^2 ≤
      prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} := by
  exact AggregateSplits.aggregate_power family hne n hn hd huniform hcount μ hμ α t hα ht calibrated slack

theorem common_shift_bound {E : Type*} [Fintype E]
    (τ : ℝ) (test : (E → ℝ) → ℝ) (hmeas : Measurable test)
    (hvalues : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |(∫ z, test (fun e => z e + τ) ∂(gaussianScores E)) -
      (∫ z, test z ∂(gaussianScores E))| ≤
      Real.sqrt (Real.exp ((Fintype.card E : ℝ) * τ^2) - 1) := by
  exact AggregateSplits.common_shift_bound τ test hmeas hvalues

theorem pair_power_upper (crosses : ∀ n : ℕ, Fin (diagonalCount n) → Fin (diagonalCount n) → Prop)
    (τ u : ℕ → ℝ) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2) (hτ : ∀ n, 0 ≤ τ n)
    (small : Tendsto (fun n => τ n * Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0))
    (calibrated : ∀ n, 4 ≤ n → (normalCDF (u n))^(excludedCount n) = 1 - α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (gaussianScores (Fin (diagonalCount n)))
        {z | pairEvent (crosses n) (u n) (fun e => z e + τ n)} ≤
          1 - (1 - Real.log (1 - α)) * (1 - α) + ε := by
  exact AggregateSplits.pair_power_upper crosses τ u α hα hτ small calibrated

theorem confidence_coverage {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (s : ℕ) (hu : UniformCard family s)
    (S : Finset E) (hS : S ∈ family) (μ : E → ℝ) (ho : ∀ e ∉ S, μ e = 0)
    (hi : ∀ e ∈ S, 0 ≤ μ e) (t c γ η : ℝ) (ht : 0 < t) (hc : 0 < c)
    (cut : prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t) = γ)
    (interval : (2 * normalCDF c - 1)^s = 1 - η) :
    let p := prob (gaussianScores E) {z | ContainsTree family t c (fun e => μ e + z e) μ}
    (1 - γ) * (1 - η) ≤ p ∧
      ((∀ e ∈ S, 0 < μ e) → p = (1 - γ) * (1 - η)) := by
  exact AggregateSplits.confidence_coverage family s hu S hS μ ho hi t c γ η ht hc cut interval

theorem confidence_nonempty {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (y : E → ℝ) (t c : ℝ)
    (hc : 0 ≤ c) :
    (∃ μ, ContainsTree family t c y μ) ↔ aggregate family y ≤ t := by
  exact AggregateSplits.confidence_nonempty family hne y t c hc

theorem site_confidence {E Ω : Type*} [Fintype E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l)
    (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) (h : siteModel P X μ)
    (a : E → ℝ) (ha : weightsOn a) (t B : ℝ) (hB : 0 < B) :
    prob P {z | B < potential a t (average X z) μ} ≤
      2 * Real.exp (t^2/(8*l)) / B := by
  exact AggregateSplits.site_confidence P l hl X μ h a ha t B hB

theorem adaptive_budget {E : Type*} [Fintype E] (a b x y : E → ℝ) (C t B r : ℝ)
    (hb : weightsOn b) (hc : 0 ≤ C) (ht : 0 < t) (hload : ∀ i, b i ≤ C*a i)
    (hB : potential a t x y ≤ B) (hr : C*B ≤ Real.exp (t*r)) :
    discrepancy b x y ≤ r := by
  exact AggregateSplits.adaptive_budget a b x y C t B r hb hc ht hload hB hr

theorem linear_interval {E : Type*} [Fintype E] (a x y M : E → ℝ) (C t B r s : ℝ)
    (hs : 0 < s) (hc : 0 ≤ C) (ht : 0 < t) (hn : ∑ i, |M i| = s)
    (hload : ∀ i, |M i| ≤ s*(C*a i))
    (hB : potential a t x y ≤ B) (hr : C*B ≤ Real.exp (t*r)) :
    |(∑ i, M i * x i) - ∑ i, M i * y i| ≤ s*r := by
  exact AggregateSplits.linear_interval a x y M C t B r s hs hc ht hn hload hB hr

theorem tree_four_point {T J : Type*} [Fintype J] (s : J → T → Bool) (b : J → ℝ)
    (h : compatibleSupport s b) (a u c d : T) :
    gap (quartet a u c d) (splitDistances s b) ≤ 0 := by
  exact AggregateSplits.tree_four_point s b h a u c d

theorem quartet_test {E Q Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Q] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l)
    (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) (h : siteModel P X μ)
    (a : E → ℝ) (ha : weightsOn a) (t C r : ℝ) (ht : 0 < t) (hc : 0 < C)
    (I : Q → Fin 6 → E) :
    ((∀ q, gap (I q) μ ≤ 0) →
      prob P {z | witnessed a C r I (average X z)} ≤
        2*C * Real.exp (t^2/(8*l)-t*r)) ∧
    (∀ ω, admissible a C I ω → 12*r < ∑ q, ω q * gap (I q) μ →
      prob P {z | ¬witnessed a C r I (average X z)} ≤
        2*C * Real.exp (t^2/(8*l)-t*r)) := by
  exact AggregateSplits.quartet_test P l hl X μ h a ha t C r ht hc I

theorem site_tree_test {T J Q Ω : Type*} [Fintype T] [DecidableEq T] [Fintype J]
    [Fintype Q] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℕ) (hl : 0 < l) (X : Fin l → Ω → T × T → ℝ) (s : J → T → Bool) (b : J → ℝ)
    (h : siteModel P X (splitDistances s b)) (hb : compatibleSupport s b)
    (a : T × T → ℝ) (ha : weightsOn a) (C r : ℝ) (hc : 0 < C) (hr : 0 < r)
    (u v w z : Q → T) :
    prob P {x | witnessed a C r (fun q => quartet (u q) (v q) (w q) (z q)) (average X x)} ≤
      2*C * Real.exp (-2*l*r^2) := by
  exact AggregateSplits.site_tree_test P l hl X s b h hb a ha C r hc hr u v w z

theorem circular_linear_inverse {t : ℕ} (size : 3 ≤ t) (i j : Fin t) (ij : i < j)
    (r : Fin t → Fin t → ℝ) :
    circularCoefficient (fun u v => ∑ a, ∑ b, if a < b then r a b * splitColumn a b u v else 0)
      i j = r i j := by
  exact AggregateSplits.circular_linear_inverse size i j ij r

theorem all_pairs {E Ω : Type*} [Fintype E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l)
    (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) (h : siteModel P X μ)
    (t r : ℝ) (ht : 0 < t) :
    prob P {z | ∃ e, r < |average X z e - μ e|} ≤
      2*(Fintype.card E:ℝ) * Real.exp (t^2/(8*l)-t*r) := by
  exact AggregateSplits.all_pairs P l hl X μ h t r ht

theorem circle_transfer (n : ℕ) (hn : 3 ≤ n) (x μ : Fin n × Fin n → ℝ) (r : ℝ)
    (h : ∀ e, |x e - μ e| ≤ r) : simultaneousCircle x μ r := by
  exact AggregateSplits.circle_transfer n hn x μ r h

theorem circle_intervals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l) (n : ℕ) (hn : 3 ≤ n)
    (X : Fin l → Ω → Fin n × Fin n → ℝ) (μ : Fin n × Fin n → ℝ) (h : siteModel P X μ)
    (r : ℝ) (hr : 0 < r) :
    prob P {z | ¬simultaneousCircle (average X z) μ r} ≤
      2*(n:ℝ)^2 * Real.exp (-2*l*r^2) := by
  exact AggregateSplits.circle_intervals P l hl n hn X μ h r hr

theorem crossing_criterion (n : ℕ) (a b : ℕ × ℕ) (ha : internal n a) (hb : internal n b) :
    incompatible n a b ↔ (interlaces a b ∨ interlaces b a) := by
  exact AggregateSplits.crossing_criterion n a b ha hb

theorem diagonal_card {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) : Fintype.card E = diagonalCount n := by
  exact AggregateSplits.diagonal_card n hn D hD

theorem noncrossing (i j : ℕ) (S : Finset (ℕ × ℕ)) (h : IntervalTriangulation i j S) :
    ∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) := by
  exact AggregateSplits.noncrossing i j S h

theorem triangle_card (i j : ℕ) (S : Finset (ℕ × ℕ)) (h : IntervalTriangulation i j S) :
    S.card = j - i - 1 := by
  exact AggregateSplits.triangle_card i j S h

theorem triangle_count (i j : ℕ) (F : Finset (Finset (ℕ × ℕ)))
    (h : ∀ S ∈ F, IntervalTriangulation i j S) : F.card ≤ 4^(j-i-1) := by
  exact AggregateSplits.triangle_count i j F h

theorem completion (i j : ℕ) (S : Finset (ℕ × ℕ)) (hl : i < j)
    (bound : ∀ a ∈ S, i ≤ a.1 ∧ a.1 + 1 < a.2 ∧ a.2 ≤ j)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)) :
    ∃ T, IntervalTriangulation i j T ∧ S ⊆ T := by
  exact AggregateSplits.completion i j S hl bound free

theorem extend_diagonals {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) (F : CompletionFamily E) (hc : triangular n D F)
    (S : Finset E) : independent D S ↔ ∃ T ∈ F, S ⊆ T := by
  exact AggregateSplits.extend_diagonals n hn D hD F hc S

theorem polygon_family {E : Type*} [Fintype E] [DecidableEq E]
    (n : ℕ) (hn : 4 ≤ n) (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (F : CompletionFamily E) (hc : triangular n D F) :
    F.Nonempty ∧ UniformCard F (n-3) ∧ F.card ≤ 4^(n-2) ∧
      (∀ S ∈ F, ∀ i ∈ S, ∀ j ∈ S, ¬crosses D i j) ∧
      (∀ S ∈ F, ∀ i ∉ S, ∃ j ∈ S, crosses D i j) := by
  exact AggregateSplits.polygon_family n hn D hD F hc

theorem bellman_exists (weights : ℕ → ℕ → ℝ) (n : ℕ) :
    ∃ table, BellmanMax weights table n := by
  exact AggregateSplits.bellman_exists weights n

theorem optimal_score {E : Type*} [Fintype E] [DecidableEq E]
    (n : ℕ) (hn : 4 ≤ n) (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (F : CompletionFamily E) (hc : triangular n D F)
    (y : E → ℝ) (weights table : ℕ → ℕ → ℝ)
    (base : weights 0 (n-1) = 0) (cost : ∀ e, weights (D e).1 (D e).2 = w (y e))
    (hb : BellmanMax weights table n) :
    aggregate F y = (∑ i, w (y i)) - table 0 (n-1) := by
  exact AggregateSplits.optimal_score n hn D hD F hc y weights table base cost hb

theorem gaussian_size (family : CompletionFamily E) (hne : family.Nonempty) (s : ℕ)
    (hu : UniformCard family s) (t : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} = r} =
      prob (positiveSquareLaw (Fintype.card E - s)) (Set.Ioi t) := by
  exact AggregateSplits.gaussian_size family hne s hu t

theorem simulated_bound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U V : Ω → ℝ)
    (hv : Measurable V) (h : ∀ z, U z ≤ V z) (o : ι) (k : ℕ) :
    prob (Measure.pi (fun _ : ι => P))
        {z | ((univ.erase o).filter (fun i => U (z o) ≤ V (z i))).card + 1 ≤ k} ≤
      (k:ℝ)/Fintype.card ι := by
  exact AggregateSplits.simulated_bound P U V hv h o k

theorem positive_tail (q : ℕ) :
    ContinuousOn (fun x => prob (positiveSquareLaw q) (Set.Ioi x)) (Set.Ici 0) ∧
    prob (positiveSquareLaw q) (Set.Ioi 0) = 1 - 1 / 2^q := by
  exact AggregateSplits.positive_tail q

theorem aggregate_cut (q : ℕ) (α : ℝ) (hα : 0 < α ∧ α < 1 - 1 / 2^q) :
    ∃ t : ℝ, 0 < t ∧ prob (positiveSquareLaw q) (Set.Ioi t) = α := by
  exact AggregateSplits.aggregate_cut q α hα

theorem confidence_cut (s : ℕ) (hs : 0 < s) (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ c, 0 < c ∧ (2*normalCDF c-1)^s = 1-η := by
  exact AggregateSplits.confidence_cut s hs η hη

theorem w_moments :
    (∫ x, w x ∂stdNormal) = 1/2 ∧ (∫ x, w x ^ 2 ∂stdNormal) = 3/2 := by
  exact AggregateSplits.w_moments

theorem positive_mean : 2 * (∫ x, max 0 x ∂stdNormal) = Real.sqrt (2 / Real.pi) := by
  exact AggregateSplits.positive_mean

theorem square_exponential : (∫ x, Real.exp (x^2/4) ∂stdNormal) = Real.sqrt 2 := by
  exact AggregateSplits.square_exponential

theorem positive_exponential :
    (∫ x, Real.exp (w x/4) ∂stdNormal) = (1 + Real.sqrt 2)/2 := by
  exact AggregateSplits.positive_exponential

theorem one_sided {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (hX : MemLp X 2 ν) {A : Set Ω} (b v : ℝ) (hb : 0 < b)
    (hv : Var[X; ν] ≤ v)
    (hA : (∀ x ∈ A, X x + b ≤ ∫ y, X y ∂ν) ∨ (∀ x ∈ A, (∫ y, X y ∂ν) + b ≤ X x)) :
    prob ν A ≤ v / (v + b^2) := by
  exact AggregateSplits.one_sided hX b v hb hv hA

theorem quantile_bound (q : ℕ) (α t : ℝ) (hα : 0 < α)
    (hc : prob (positiveSquareLaw q) (Set.Ioi t) = α) :
    t ≤ q/2 + Real.sqrt (5*q*(1-α)/(4*α)) := by
  exact AggregateSplits.quantile_bound q α t hα hc

theorem general_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (s : ℕ) (hu : UniformCard family s)
    (μ ν : E → ℝ) (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ μ i) (t r d b v : ℝ)
    (hd : ∀ S ∈ family, (∑ i ∈ S, (ν i)^2) ≤ d) (hb : 0 < b)
    (hg : t + (r + 2*Real.sqrt (d*r)) + b ≤
      Fintype.card E/2 + Real.sqrt (2/Real.pi) * ∑ i, ν i)
    (hv : 3 * (Fintype.card E : ℝ) + 4 * (∑ i, (ν i)^2) ≤ v) :
    1 - family.card * (((1 + Real.sqrt 2)/2)^s * Real.exp (-(r/4))) - v/(v+b^2) ≤
      prob (gaussianScores E) {z | t < aggregate family (fun e => μ e + z e)} := by
  exact AggregateSplits.general_power family hne s hu μ ν hν t r d b v hd hb hg hv

theorem capped_power {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (n : ℕ) (hn : 4 ≤ n)
    (hd : Fintype.card E = diagonalCount n) (hu : UniformCard family (n - 3))
    (hc : family.card ≤ 4^n) (μ ν : E → ℝ) (hμ : ∀ e, ν e ≤ μ e)
    (hν : ∀ i, 0 ≤ ν i ∧ ν i ≤ 1) (α t b : ℝ) (hα : 0 < α)
    (calibrated : prob (positiveSquareLaw (excludedCount n)) (Set.Ioi t) = α)
    (hb : 0 < b)
    (hg : b ≤ Real.sqrt (2/Real.pi) * (∑ i, ν i) + ((n-3:ℕ) : ℝ)/2 -
      (10 + 2*Real.sqrt 10) * n - Real.sqrt (5*excludedCount n*(1-α)/(4*α))) :
    1 - Real.exp (-(5/2)*(1 - Real.log 2)*(n:ℝ)) -
      7 * (Fintype.card E : ℝ) / (7 * Fintype.card E + b^2) ≤
        prob (gaussianScores E) {z | t < aggregate family (fun i => μ i + z i)} := by
  exact AggregateSplits.capped_power family hne n hn hd hu hc μ ν hμ hν α t b hα calibrated hb hg

theorem shift_bound {E : Type*} [Fintype E]
    (μ : E → ℝ) (test : (E → ℝ) → ℝ) (hmeas : Measurable test)
    (hvalues : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    |(∫ z, test (fun e => z e + μ e) ∂gaussianScores E) -
      (∫ z, test z ∂gaussianScores E)| ≤
      Real.sqrt (Real.exp (∑ i, (μ i)^2) - 1) / 2 := by
  exact AggregateSplits.shift_bound μ test hmeas hvalues

theorem dense_consistency (F : ∀ n : ℕ, CompletionFamily (Fin (diagonalCount n)))
    (μ ν : ∀ n : ℕ, Fin (diagonalCount n) → ℝ) (α : ℝ) (t : ℕ → ℝ) (hα : 0 < α)
    (hf : ∀ n, 4 ≤ n → (F n).Nonempty ∧ UniformCard (F n) (n-3) ∧ (F n).card ≤ 4^n)
    (hs : ∀ n i, 0 ≤ ν n i ∧ ν n i ≤ 1 ∧ ν n i ≤ μ n i)
    (hc : ∀ n, 4 ≤ n → prob (positiveSquareLaw (excludedCount n)) (Set.Ioi (t n)) = α)
    (hg : Tendsto (fun n => (∑ i, ν n i) / n) atTop atTop) :
    Tendsto (fun n => prob (gaussianScores (Fin (diagonalCount n)))
      {z | t n < aggregate (F n) (fun i => μ n i + z i)}) atTop (𝓝 1) := by
  exact AggregateSplits.dense_consistency F μ ν α t hα hf hs hc hg

theorem common_consistency (F : ∀ n : ℕ, CompletionFamily (Fin (diagonalCount n)))
    (τ : ℕ → ℝ) (α : ℝ) (t : ℕ → ℝ) (hα : 0 < α)
    (hf : ∀ n, 4 ≤ n → (F n).Nonempty ∧ UniformCard (F n) (n-3) ∧ (F n).card ≤ 4^n)
    (hs : ∀ n, 0 ≤ τ n)
    (hc : ∀ n, 4 ≤ n → prob (positiveSquareLaw (excludedCount n)) (Set.Ioi (t n)) = α)
    (hg : Tendsto (fun n : ℕ => (n:ℝ) * τ n) atTop atTop) :
    Tendsto (fun n => prob (gaussianScores (Fin (diagonalCount n)))
      {z | t n < aggregate (F n) (fun i => τ n + z i)}) atTop (𝓝 1) := by
  exact AggregateSplits.common_consistency F τ α t hα hf hs hc hg

theorem weak_shift (τ : ℕ → ℝ) (small : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 0))
    (test : ∀ n, (Fin (diagonalCount n) → ℝ) → ℝ)
    (hm : ∀ n, Measurable (test n)) (hb : ∀ n z, 0 ≤ test n z ∧ test n z ≤ 1) :
    Tendsto (fun n => |(∫ z, test n (fun i => z i + τ n) ∂gaussianScores (Fin (diagonalCount n))) -
      (∫ z, test n z ∂gaussianScores (Fin (diagonalCount n)))|) atTop (𝓝 0) := by
  exact AggregateSplits.weak_shift τ small test hm hb

theorem pair_size {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (s : ℕ) (hu : UniformCard family s)
    (crosses : E → E → Prop)
    (free : ∀ S ∈ family, ∀ i ∈ S, ∀ j ∈ S, ¬crosses i j)
    (maximal : ∀ S ∈ family, ∀ i ∉ S, ∃ j ∈ S, crosses i j) (u : ℝ) :
    sSup {r | ∃ μ : E → ℝ, NullSignal family μ ∧
        prob (gaussianScores E) {z | pairEvent crosses u (fun i => μ i + z i)} = r} =
      1 - normalCDF u ^ (Fintype.card E - s) := by
  exact AggregateSplits.pair_size family hne s hu crosses free maximal u

theorem pair_cut (q : ℕ) (α : ℝ) (hα : 0 < α ∧ α < 1 - 1 / 2^q) :
    ∃ u, 0 < u ∧ normalCDF u ^ q = 1-α := by
  exact AggregateSplits.pair_cut q α hα

theorem at_least_two {E : Type*} [Fintype E] (crosses : E → E → Prop) (u τ : ℝ) :
    prob (gaussianScores E) {z | pairEvent crosses u (fun e => z e + τ)} ≤
      1 - (normalCDF (u-τ) ^ Fintype.card E + Fintype.card E *
        ((1 - normalCDF (u-τ)) * normalCDF (u-τ) ^ (Fintype.card E - 1))) := by
  exact AggregateSplits.at_least_two crosses u τ

theorem tail_shift (u τ R : ℝ) (hτ : 0 ≤ τ) (hR : 0 ≤ R) :
    1 - normalCDF (u-τ) ≤ Real.exp (τ*R) * (1 - normalCDF u + Real.exp (-(R^2/2))) := by
  exact AggregateSplits.tail_shift u τ R hτ hR

theorem truncated_tail (u τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (hn : 4 ≤ n) :
    excludedCount n * (1 - normalCDF (u-τ)) ≤
      Real.exp (Real.sqrt 6*(τ*Real.sqrt (Real.log n))) *
        (excludedCount n * (1 - normalCDF u) + 1/n) := by
  exact AggregateSplits.truncated_tail u τ hτ n hn

theorem pair_finite {E : Type*} [Fintype E] (crosses : E → E → Prop)
    (n : ℕ) (hn : 4 ≤ n) (hm : Fintype.card E = diagonalCount n)
    (τ u α : ℝ) (hτ : 0 ≤ τ) (hα : 0 < α ∧ α < 1 / 2)
    (calibrated : normalCDF u ^ excludedCount n = 1-α) :
    prob (gaussianScores E) {z | pairEvent crosses u (fun e => z e + τ)} ≤
      1 - (1-Real.log (1-α)) * (1-α - Real.log (1-α) - inflation n τ (-Real.log (1-α))) := by
  exact AggregateSplits.pair_finite crosses n hn hm τ u α hτ hα calibrated

theorem crossing_count {E : Type*} [Fintype E] (n : ℕ) (D : E ↪ ℕ × ℕ) (hD : labels n D) :
    (crossings D).card ≤ n.choose 4 := by
  exact AggregateSplits.crossing_count n D hD

theorem crossing_bound {E : Type*} [Fintype E] (n : ℕ) (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (u τ : ℝ) :
    prob (gaussianScores E) {z | pairEvent (crosses D) u (fun e => z e + τ)} ≤
      (n.choose 4 : ℝ) * (1 - normalCDF (u-τ))^2 := by
  exact AggregateSplits.crossing_bound n D hD u τ

theorem crossing_ratio (n : ℕ) (hn : 4 ≤ n) :
    (n.choose 4 : ℝ) ≤ (1 + 20/(n:ℝ))/6 * (excludedCount n : ℝ)^2 := by
  exact AggregateSplits.crossing_ratio n hn

theorem crossing_finite {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) (u τ α : ℝ) (hτ : 0 ≤ τ) (hα : 0 < α ∧ α < 1/2)
    (hc : normalCDF u ^ excludedCount n = 1-α) :
    prob (gaussianScores E) {z | pairEvent (crosses D) u (fun e => z e + τ)} ≤
      (1+20/(n:ℝ))/6 *
        (Real.exp (Real.sqrt 6*(τ*Real.sqrt (Real.log n))) * (-Real.log (1-α)+1/n))^2 := by
  exact AggregateSplits.crossing_finite n hn D hD u τ α hτ hα hc

theorem crossing_power
    (D : ∀ n, Fin (diagonalCount n) ↪ ℕ × ℕ) (hD : ∀ n, 4 ≤ n → labels n (D n))
    (τ u : ℕ → ℝ) (α : ℝ) (hα : 0 < α ∧ α < 1/2) (hτ : ∀ n, 0 ≤ τ n)
    (small : Tendsto (fun n => τ n * Real.sqrt (Real.log (n:ℝ))) atTop (𝓝 0))
    (calibrated : ∀ n, 4 ≤ n → normalCDF (u n) ^ excludedCount n = 1-α) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      prob (gaussianScores (Fin (diagonalCount n)))
        {z | pairEvent (crosses (D n)) (u n) (fun e => z e + τ n)} ≤
        (-Real.log (1-α))^2/6 + ε := by
  exact AggregateSplits.crossing_power D hD τ u α hα hτ small calibrated

end AggregateSplitsTarget
