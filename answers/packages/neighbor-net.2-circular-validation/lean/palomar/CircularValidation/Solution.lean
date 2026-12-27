module

public import CircularValidation

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
open Finset Filter Topology MeasureTheory
open scoped Classical

theorem circular_coordinates {n : ℕ} (d : Distance n) (hd : isDissimilarity d) :
    reconstruct (coefficient d) = d ∧
      (∀ w : Chord n → ℝ, reconstruct w = d →
        ∀ p ∈ chords n, coefficient d p = w p) ∧
      (circular d ↔ ∀ p ∈ chords n, 0 ≤ coefficient d p) := by
  exact Proof.circular_coordinates d hd

theorem coordinate_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (σ : Order n) (p : Chord n) :
    |coefficient (inOrder σ observed) p - coefficient (inOrder σ d) p| ≤ 2 * ε := by
  exact Proof.coordinate_error d observed ε h σ p

theorem quartet_gap_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (q : Quartet n) :
    |gap observed q - gap d q| ≤ 4 * ε := by
  exact Proof.quartet_gap_error d observed ε h q

theorem intrinsic_weight {n : ℕ} (d : Distance n) (h : circular d)
    (B : Fin n → Prop) (b : properSide B) :
    (∀ p ∈ chords n, aligned B p → isolation d B = coefficient d p) ∧
    ((∀ p ∈ chords n, ¬ aligned B p) → isolation d B = 0) := by
  exact Proof.intrinsic_weight d h B b

theorem isolation_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (B : Fin n → Prop) (b : properSide B) (σ : Order n) :
    isolation (inOrder σ d) (B ∘ σ) = isolation d B ∧
      |isolation observed B - isolation d B| ≤ 2 * ε := by
  exact Proof.isolation_error d observed ε h B b σ

theorem canonical_split {n : ℕ} (d : Distance n) (B : Fin n → Prop) (b : properSide B)
    (σ : Order n) (h : circular (inOrder σ d)) :
    (∀ p ∈ chords n, aligned (B ∘ σ) p → isolation d B = coefficient (inOrder σ d) p) ∧
    ((∀ p ∈ chords n, ¬ aligned (B ∘ σ) p) → isolation d B = 0) := by
  exact Proof.canonical_split d B b σ h

theorem isolation_conflict {n : ℕ} (d : Distance n) (o : isDissimilarity d)
    (B C : Fin n → Prop) (t : Quartet n) (b : paired B t) (c : side C t.a t.e t.c t.b) :
    t.distinct ∧ 2 * min (isolation d B) (isolation d C) ≤ gap d t := by
  exact Proof.isolation_conflict d o B C t b c

theorem mixture {n : ℕ} {I : Type} [Fintype I] (w : I → ℝ) (h : ∀ i, 0 ≤ w i)
    (D : I → Distance n) (σ : Order n) (b : ∀ i, circular (inOrder σ (D i))) :
    circular (inOrder σ (blend w D)) ∧
    ∀ B, properSide B → isolation (blend w D) B = ∑ i, w i * isolation (D i) B := by
  exact Proof.mixture w h D σ b

theorem star_alias :
    (∀ i, treeCondition (simpleCut (patterns i))) ∧
    blend (fun _ : Fin 3 => 1/3) (fun i => simpleCut (patterns i)) = star ∧
    isolation (simpleCut (patterns 0)) (fun i => i.val < 2) = 1 ∧
    isolation star (fun i => i.val < 2) = 0 := by
  exact Proof.star_alias

theorem crossing_quartet_lower_bound {n : ℕ} (d : Distance n) (hc : circular d)
    (p q : Chord n) (hp : p ∈ chords n) (hq : q ∈ chords n) (hx : crossing p q) :
    (witness p q).distinct ∧
      2 * min (coefficient d p) (coefficient d q) ≤ gap d (witness p q) := by
  exact Proof.crossing_quartet_lower_bound d hc p q hp hq hx

theorem strongest_pair_exists {n : ℕ} (hn : 4 ≤ n) (w : Chord n → ℝ) :
    ∃ p q : Chord n, strongestPair w p q := by
  exact Proof.strongest_pair_exists hn w

theorem selected_order_joint_soundness {n : ℕ} (d observed : Distance n)
    (ε : ℝ) (h : within ε observed d) (σ : Order n) (q : Quartet n) :
    ¬ reportsError ε (inOrder σ d) (inOrder σ observed) q := by
  exact Proof.selected_order_joint_soundness d observed ε h σ q

theorem selected_order_level {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (d : Distance n) (observed : Ω → Distance n) (σ : Ω → Order n)
    (picked : Ω → Quartet n) (ε : ℝ) (α : ENNReal)
    (hconf : μ {ω | ¬ within ε (observed ω) d} ≤ α) :
    μ {ω | reportsError ε (inOrder (σ ω) d) (inOrder (σ ω) (observed ω)) (picked ω)} ≤ α := by
  exact Proof.selected_order_level μ d observed σ picked ε α hconf

theorem selected_order_power {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (hc : circular d) (p q u v : Chord n)
    (hbest : strongestPair (coefficient observed) p q)
    (hu : u ∈ chords n) (hv : v ∈ chords n) (hx : crossing u v)
    (hmargin : 8 * ε < min (coefficient d u) (coefficient d v)) :
    4 * ε < gap observed (witness p q) := by
  exact Proof.selected_order_power d observed ε h hc p q u v hbest hu hv hx hmargin

theorem wrong_order_example :
    fourPoint misorderedTree ∧ coefficient misorderedTree (0, 2) = 3 ∧
      coefficient misorderedTree (1, 3) = 2 ∧ coefficient misorderedTree (0, 3) < 0 ∧
      gap misorderedTree (witness (0, 2) (1, 3)) = 0 := by
  exact Proof.wrong_order_example

theorem fit_exists {n : ℕ} (d : Distance n) (h : isDissimilarity d) :
    ∃ f, fitting d f := by
  exact Proof.fit_exists d h

theorem fit_stability {n : ℕ} (d o f g : Distance n) (hd : fitting d f) (ho : fitting o g) :
    squareLoss f g ≤ squareLoss d o ∧ (d = o → f = g) := by
  exact Proof.fit_stability d o f g hd ho

theorem coefficient_norm {n : ℕ} (d o : Distance n)
    (a : isDissimilarity d) (b : isDissimilarity o) (p : Chord n) (m : p ∈ chords n) :
    (coefficient d p - coefficient o p)^2 ≤ squareLoss d o := by
  exact Proof.coefficient_norm d o a b p m

theorem dual_certificate {n : ℕ} (o f : Distance n) (a : fitting o f) :
    (∀ g z : Distance n, circular g → dualFeasible z →
      squareLoss g f ≤ dualGap o g z) ∧
    dualFeasible (f-o) ∧ dualGap o f (f-o) = 0 := by
  exact Proof.dual_certificate o f a

theorem trial_interval {n : ℕ} (d o f g z : Distance n) (ε : ℝ)
    (e : within ε o d) (y : isDissimilarity d) (b : isDissimilarity o) (a : fitting d f) (k : circular g)
    (h : dualFeasible z) (p : Chord n) (u : p ∈ chords n) :
    |coefficient g p - coefficient f p| ≤ fitRadius ε o g z := by
  exact Proof.trial_interval d o f g z ε e y b a k h p u

theorem residual_test {n : ℕ} (d o g z : Distance n) (ε : ℝ) (h : within ε o d)
    (a : circular d) (b : dualFeasible z) :
    squareLoss g o - dualGap o g z ≤ (chords n).card * ε^2 := by
  exact Proof.residual_test d o g z ε h a b

theorem projected_crossing :
    isDissimilarity lineTree ∧ treeCondition lineTree ∧ fitting lineTree lineFit ∧
    crossing (n := 6) (1,4) (3,5) ∧ coefficient lineFit (1,4) = 2 ∧
    coefficient lineFit (3,5) = 2 ∧ ¬ circular lineTree := by
  exact Proof.projected_crossing

theorem joint_coverage {n : ℕ} (d o : Distance n) (ε : ℝ) (y : isDissimilarity d) (b : isDissimilarity o)
    (h : within ε o d) : covered ε d o := by
  exact Proof.joint_coverage d o ε y b h

theorem joint_level {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (d : Distance n) (o : Ω → Distance n)
    (y : isDissimilarity d) (e : ∀ x, isDissimilarity (o x)) (ε : ℝ) (α : ENNReal)
    (h : μ {x | ¬within ε (o x) d} ≤ α) :
    μ {x | ¬covered ε d (o x)} ≤ α := by
  exact Proof.joint_level μ d o y e ε α h

theorem iid_bound {n s : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → Distance n)
    (b : ∀ x, isDissimilarity (D x)) (m : ∀ i j, Measurable (fun x => D x i j))
    (L ε : ℝ) (r : 0 < L) (t : 0 < ε) (u : 0 < s)
    (h : ∀ x i j, D x i j ∈ Set.Icc (0:ℝ) L) :
    let ν := Measure.pi fun _ : Fin s => μ
    ν.real {v | ¬within ε (average D v) (expected μ D)} ≤ riskBound n s L ε ∧
    ν.real {v | ¬covered ε (expected μ D) (average D v)} ≤ riskBound n s L ε := by
  exact Proof.iid_bound μ D b m L ε r t u h

theorem hoeffding_level {n s : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → Distance n)
    (b : ∀ x, isDissimilarity (D x)) (m : ∀ i j, Measurable (fun x => D x i j))
    (L α : ℝ) (r : 0 < L) (a : 0 < α) (u : α < 1) (hn : 2 ≤ n) (hs : 0 < s)
    (h : ∀ x i j, D x i j ∈ Set.Icc (0:ℝ) L) :
    let ν := Measure.pi fun _ : Fin s => μ
    ν.real {v | ¬covered (hoeffdingRadius n s L α) (expected μ D) (average D v)} ≤ α := by
  exact Proof.hoeffding_level μ D b m L α r a u hn hs h

theorem stable_circular_order {n : ℕ} {History : Type} [Fintype History]
    (d : Distance n) (decisionRegion : History → Set (Distance n))
    (order : History → Order n)
    (hclosed : ∀ h, IsClosed (decisionRegion h))
    (hcorrect : ∀ h, d ∈ decisionRegion h → circular (inOrder (order h) d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ h,
      observed ∈ decisionRegion h → circular (inOrder (order h) d) := by
  exact Proof.stable_circular_order d decisionRegion order hclosed hcorrect

theorem circular_consistency_radius {n : ℕ} (hn : 4 ≤ n)
    (d : Distance n) (hnotTree : ¬ fourPoint d)
    (hc : ∃ σ : Order n, circular (inOrder σ d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ σ : Order n,
      circular (inOrder σ d) → ∀ p q,
      strongestPair (coefficient (inOrder σ observed)) p q →
      4 * ε < gap (inOrder σ observed) (witness p q) := by
  exact Proof.circular_consistency_radius hn d hnotTree hc

theorem fast_consistency {n : ℕ} (hn : 4 ≤ n) (d : Distance n) (y : ¬ fourPoint d)
    (a : ∃ σ : Order n, circular (inOrder σ d))
    {H : Type} [Fintype H] (region : H → Set (Distance n)) (order : H → Order n)
    (hc : ∀ h, IsClosed (region h))
    (k : ∀ h, d ∈ region h → circular (inOrder (order h) d))
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    (o : ∀ j, Ω j → Distance n) (path : ∀ j, Ω j → H)
    (f : ∀ j x, o j x ∈ region (path j x))
    (p q : ∀ j, Ω j → Chord n)
    (best : ∀ j x, strongestPair (coefficient (inOrder (order (path j x)) (o j x))) (p j x) (q j x))
    (ε : ℕ → ℝ) (s : Tendsto ε atTop (𝓝 0))
    (t : ∀ δ > 0, Tendsto (fun j => μ j {x | ¬within δ (o j x) d}) atTop (𝓝 0)) :
    Tendsto (fun j => μ j {x | gap (inOrder (order (path j x)) (o j x))
      (witness (p j x) (q j x)) ≤ 4 * ε j}) atTop (𝓝 0) := by
  exact Proof.fast_consistency hn d y a region order hc k μ o path f p q best ε s t

theorem support_recovery {n : ℕ} (hn : 4 ≤ n) (d : Distance n) (b : isDissimilarity d) :
    ∃ t > 0, ∀ ε, 0 < ε → ε ≤ t → ∀ o, isDissimilarity o → within ε o d → recovered ε d o := by
  exact Proof.support_recovery hn d b

theorem consistent {n : ℕ} (hn : 4 ≤ n) (d : Distance n) (b : isDissimilarity d)
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    (o : ∀ j, Ω j → Distance n) (c : ∀ j x, isDissimilarity (o j x))
    (ε : ℕ → ℝ) (e : ∀ᶠ j in atTop, 0 < ε j) (s : Tendsto ε atTop (𝓝 0))
    (t : Tendsto (fun j => μ j {x | ¬within (ε j) (o j x) d}) atTop (𝓝 0)) :
    Tendsto (fun j => μ j {x | ¬recovered (ε j) d (o j x)}) atTop (𝓝 0) := by
  exact Proof.consistent hn d b μ o c ε e s t

end CircularValidation
