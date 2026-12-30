module

public import QuartetEvidence.Signs
public import QuartetEvidence.Power

@[expose] public section
namespace QuartetEvidenceChallenge
open QuartetEvidence

theorem multiplier_average {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (label : Ω → Fin 3) (b : ℝ) (i j : Fin 3) :
    avg p (fun x => multiplier b i j (label x)) =
      (∑ x, p x) + b * (mass p label i - mass p label j) := by
  exact QuartetEvidence.multiplier_average p label b i j

theorem multiplier_nonneg (b : ℝ) (hb : -1 ≤ b ∧ b ≤ 1)
    (i j z : Fin 3) (hij : i ≠ j) : 0 ≤ multiplier b i j z := by
  exact QuartetEvidence.multiplier_nonneg b hb i j z hij

theorem beta_bet_bounds (a b : ℕ) : -1 < betaBet a b ∧ betaBet a b < 1 := by
  exact QuartetEvidence.beta_bet_bounds a b

theorem beta_predictive_factors (a b : ℕ) :
    1 + betaBet a b = 2 * (a + 1) / (a + b + 2) ∧
    1 - betaBet a b = 2 * (b + 1) / (a + b + 2) := by
  exact QuartetEvidence.beta_predictive_factors a b

theorem pair_capital_zero : pairCapital 0 0 = 1 := by
  exact QuartetEvidence.pair_capital_zero

theorem pair_capital_left (a b : ℕ) :
    pairCapital (a + 1) b = pairCapital a b * (1 + betaBet a b) := by
  exact QuartetEvidence.pair_capital_left a b

theorem pair_capital_right (a b : ℕ) :
    pairCapital a (b + 1) = pairCapital a b * (1 - betaBet a b) := by
  exact QuartetEvidence.pair_capital_right a b

theorem beta_strategy_bounds {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) :
    -1 ≤ betaStrategy label axis use h ∧ betaStrategy label axis use h ≤ 1 := by
  exact QuartetEvidence.beta_strategy_bounds label axis use h

theorem beta_wealth_counts {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) :
    wealth (factor label axis (betaStrategy label axis use)) h =
      pairCapital (pairCounts label axis use h).1 (pairCounts label axis use h).2 := by
  exact QuartetEvidence.beta_wealth_counts label axis use h

theorem stopped_capital_le {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (stop : List Ω → Bool) (w : List Ω → ℝ)
    (hstep : ∀ h, (∑ x, p h x * w (x :: h)) ≤ w h)
    (n : ℕ) (h : List Ω) : stopped p stop w n h ≤ w h := by
  exact QuartetEvidence.stopped_capital_le p hp stop w hstep n h

theorem axis_step {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hs : ∀ h, ∑ x, p h x = 1) (label : Ω → Fin 3)
    (axis : Fin 3) (bet : List Ω → ℝ) (hn : AxisNull p label axis)
    (h : List Ω) :
    (∑ x, p h x * wealth (factor label axis bet) (x :: h)) =
      wealth (factor label axis bet) h := by
  exact QuartetEvidence.axis_step p hs label axis bet hn h

theorem cut_nonneg {Ω : Type*} (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (hb : ∀ axis h, -1 ≤ bet axis h ∧ bet axis h ≤ 1)
    (h : List Ω) : 0 ≤ cutEvidence label bet h := by
  exact QuartetEvidence.cut_nonneg label bet hb h

theorem stopped_cut_evalue {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (stop : List Ω → Bool) (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (hn : ∃ axis, AxisNull p label axis)
    (n : ℕ) : stopped p stop (cutEvidence label bet) n [] ≤ 1 := by
  exact QuartetEvidence.stopped_cut_evalue p hp hs stop label bet hn n

theorem hit_capital_bound {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (event : List Ω → Bool) (w : List Ω → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hstep : ∀ h, ∑ x, p h x * w (x :: h) ≤ w h)
    (c : ℝ) (hc : 0 ≤ c) (hcross : ∀ h, event h = true → 1 ≤ c * w h)
    (n : ℕ) (h : List Ω) : hitProb p event n h ≤ c * w h := by
  exact QuartetEvidence.hit_capital_bound p hp event w hw hstep c hc hcross n h

theorem cut_crossing_bound {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (bet : Fin 3 → List Ω → ℝ)
    (hb : ∀ axis h, -1 ≤ bet axis h ∧ bet axis h ≤ 1)
    (hn : ∃ axis, AxisNull p label axis) (δ : ℝ) (hδ : 0 ≤ δ)
    (event : List Ω → Bool) (hevent : ∀ h, event h = true → 1 ≤ δ * cutEvidence label bet h)
    (n : ℕ) : hitProb p event n [] ≤ δ := by
  exact QuartetEvidence.cut_crossing_bound p hp hs label bet hb hn δ hδ event hevent n

theorem familywise_crossing_bound {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (nulls : Finset Q)
    (label : Q → Ω → Fin 3) (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (δ : Q → ℝ) (hδ : ∀ q ∈ nulls, 0 ≤ δ q)
    (event : List Ω → Bool)
    (hevent : ∀ h, event h = true →
      ∃ q ∈ nulls, 1 ≤ δ q * cutEvidence (label q) (bet q) h)
    (n : ℕ) : hitProb p event n [] ≤ ∑ q ∈ nulls, δ q := by
  exact QuartetEvidence.familywise_crossing_bound p hp hs nulls label bet hb hn δ hδ event hevent n

theorem fdp_bound {Q : Type*} [DecidableEq Q] (nulls rejected : Finset Q)
    (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (e : Q → ℝ) (he : ∀ q ∈ nulls, 0 ≤ e q)
    (hsc : SelfConsistent m α e rejected) :
    fdp nulls rejected ≤ α / m * ∑ q ∈ nulls, e q := by
  exact QuartetEvidence.fdp_bound nulls rejected m hm α hα e he hsc

theorem threshold_selfconsistent {Q : Type*} [DecidableEq Q]
    (all : Finset Q) (α : ℝ) (hα : 0 ≤ α) (e : Q → ℝ)
    (he : ∀ q ∈ all, 0 ≤ e q) (k : ℕ)
    (hk : k ≤ (thresholdSet all α e k).card) :
    SelfConsistent all.card α e (thresholdSet all α e k) := by
  exact QuartetEvidence.threshold_selfconsistent all α hα e he k hk

theorem stopped_fdr {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (nulls : Finset Q) (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (label : Q → Ω → Fin 3) (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (rejected : List Ω → Finset Q)
    (hsc : ∀ h, SelfConsistent m α (fun q => cutEvidence (label q) (bet q) h) (rejected h))
    (n : ℕ) :
    stopped p stop (fun h => fdp nulls (rejected h)) n [] ≤ α * nulls.card / m := by
  exact QuartetEvidence.stopped_fdr p hp hs stop nulls m hm α hα label bet hb hn rejected hsc n

theorem stopped_fdr_level {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (nulls : Finset Q) (m : ℕ) (hm : 0 < m) (hcard : nulls.card ≤ m)
    (α : ℝ) (hα : 0 ≤ α) (label : Q → Ω → Fin 3)
    (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (rejected : List Ω → Finset Q)
    (hsc : ∀ h, SelfConsistent m α (fun q => cutEvidence (label q) (bet q) h) (rejected h))
    (n : ℕ) : stopped p stop (fun h => fdp nulls (rejected h)) n [] ≤ α := by
  exact QuartetEvidence.stopped_fdr_level p hp hs stop nulls m hm hcard α hα label bet hb hn rejected hsc n

theorem universal_one_locus_iff (g : Fin 3 → ℝ) :
    (∀ p : Fin 3 → ℝ, ProbVector p → CutVector p → ∑ i, p i * g i ≤ 1) ↔
      ∀ i, g i ≤ 1 := by
  exact QuartetEvidence.universal_one_locus_iff g

theorem current_locus_selection_bias (b : ℝ) (hb : 0 < b) :
    (1 / 2 : ℝ) * (1 + b) + (1 / 2 : ℝ) * 1 = 1 + b / 2 ∧
    1 < (1 / 2 : ℝ) * (1 + b) + (1 / 2 : ℝ) * 1 := by
  exact QuartetEvidence.current_locus_selection_bias b hb

theorem sign_coverage (p : Fin 3 → ℝ) (R : Fin 3 → Fin 3 → Prop) (hs : SoundSigns p R) :
    (Star p → KeepsStar R) ∧ ∀ r, TreeRay p r → KeepsRay R r := by
  exact QuartetEvidence.sign_coverage p R hs

theorem sign_exact (p : Fin 3 → ℝ) (R : Fin 3 → Fin 3 → Prop)
    (hs : ∀ i j, R i j ↔ p j < p i) :
    (KeepsStar R ↔ Star p) ∧ ∀ r, KeepsRay R r ↔ TreeRay p r := by
  exact QuartetEvidence.sign_exact p R hs

theorem directed_step {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hs : ∀ h, ∑ x, p h x = 1) (label : Ω → Fin 3) (i j : Fin 3)
    (b : List Ω → ℝ) (hb : ∀ h, 0 ≤ b h ∧ b h ≤ 1)
    (hn : ∀ h, mass (p h) label i ≤ mass (p h) label j)
    (h : List Ω) :
    ∑ x, p h x * directed label i j b (x :: h) ≤ directed label i j b h := by
  exact QuartetEvidence.directed_step p hs label i j b hb hn h

theorem sign_family {Ω J : Type*} [Fintype Ω]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (nulls : Finset J) (label : J → Ω → Fin 3) (i j : J → Fin 3)
    (b : J → List Ω → ℝ) (hb : ∀ k ∈ nulls, ∀ h, 0 ≤ b k h ∧ b k h ≤ 1)
    (hn : ∀ k ∈ nulls, ∀ h, mass (p h) (label k) (i k) ≤ mass (p h) (label k) (j k))
    (δ : J → ℝ) (hd : ∀ k ∈ nulls, 0 ≤ δ k)
    (event : List Ω → Bool)
    (he : ∀ h, event h = true → ∃ k ∈ nulls,
      1 ≤ δ k * directed (label k) (i k) (j k) (b k) h)
    (n : ℕ) : hitProb p event n [] ≤ ∑ k ∈ nulls, δ k := by
  exact QuartetEvidence.sign_family p hp hs nulls label i j b hb hn δ hd event he n

theorem inverse_factor (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2) (i j z : Fin 3) :
    0 < multiplier b i j z ∧
    (multiplier b i j z)⁻¹ ≤ multiplier (-b) i j z + 2 * b^2 := by
  exact QuartetEvidence.inverse_factor b hb top i j z

theorem inverse_mean {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (label : Ω → Fin 3)
    (i j : Fin 3) (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2)
    (gap : 3*b ≤ mass p label i - mass p label j) :
    ∑ x, p x * (multiplier b i j (label x))⁻¹ ≤ 1 - b^2 := by
  exact QuartetEvidence.inverse_mean p hp hs label i j b hb top gap

theorem inverse_decay {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (i j : Fin 3) (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2)
    (gap : ∀ h, 3*b ≤ mass (p h) label i - mass (p h) label j)
    (n : ℕ) (h : List Ω) :
    stopped p (fun _ => false) (fun g => (directed label i j (fun _ => b) g)⁻¹) n h ≤
      (1 - b^2)^n * (directed label i j (fun _ => b) h)⁻¹ := by
  exact QuartetEvidence.inverse_decay p hp hs label i j b hb top gap n h

theorem directed_power {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (i j : Fin 3) (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2)
    (gap : ∀ h, 3*b ≤ mass (p h) label i - mass (p h) label j)
    (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
    stopped p (fun _ => false) (missed (directed label i j (fun _ => b)) δ) n [] ≤
      δ⁻¹ * (1 - b^2)^n := by
  exact QuartetEvidence.directed_power p hp hs label i j b hb top gap δ hd n

end QuartetEvidenceChallenge
