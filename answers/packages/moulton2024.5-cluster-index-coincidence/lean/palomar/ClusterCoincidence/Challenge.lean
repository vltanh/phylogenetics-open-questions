import Mathlib
noncomputable section
open scoped BigOperators Matrix

-- BEGIN SHARED DEFINITIONS
namespace ClusterCoincidence

variable {α : Type*} [DecidableEq α]

def Valid (F : Finset (Finset α)) : Prop := ∀ C ∈ F, C.Nonempty

def children (F : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  F.filter fun D => D ⊂ C ∧ ¬ ∃ E ∈ F, D ⊂ E ∧ E ⊂ C

def clean (F : Finset (Finset α)) (C : Finset α) : Finset α :=
  C \ (children F C).biUnion id

def arity (F : Finset (Finset α)) (C : Finset α) : ℕ :=
  (children F C).card + (clean F C).card

def indicator (C : Finset α) (x : α) : ℝ := if x ∈ C then 1 else 0

def uniformCoeff (C : Finset α) (x : α) : ℝ := indicator C x / C.card

/-- A single algebraic recurrence equivalent to the three cases in source equation (19).
The attached finset supplies the strict inclusion needed for termination. -/
def esCoeff (F : Finset (Finset α)) (C : Finset α) (x : α) : ℝ :=
  (indicator (clean F C) x +
    ∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C
termination_by C.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_filter.mp D.property).2.1

/-- Only cardinalities and maximal-child incidence occur in this condition. -/
def LocallyBalanced (F : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ x, indicator (clean F C) x + ∑ D ∈ children F C, uniformCoeff D x =
    (arity F C : ℝ) * uniformCoeff C x

def Balanced (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, LocallyBalanced F C

def CoefficientsEqual (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, ∀ x, esCoeff F C x = uniformCoeff C x

def score (F : Finset (Finset α)) (r : Finset α → α → ℝ)
    (w : Finset α → ℝ) (x : α) : ℝ := ∑ C ∈ F, w C * r C x

def FP (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  score F uniformCoeff w x

def ES (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  score F (esCoeff F) w x

def PositiveWeights (F : Finset (Finset α)) (w : Finset α → ℝ) : Prop :=
  ∀ C ∈ F, 0 < w C

def SameRanking {β : Type*} (p q : β → ℝ) : Prop :=
  ∀ x y, (p x ≤ p y ↔ q x ≤ q y)

def bump (C : Finset α) : Finset α → ℝ := fun D => 1 + if D = C then 1 else 0

def singletonAdjust [Fintype α] (w : Finset α → ℝ) (a : α → ℝ)
    (C : Finset α) : ℝ := w C + ∑ x : α, if C = {x} then a x else 0

def calibration [Fintype α] (p d : α → ℝ) (x : α) : ℝ :=
  1 + (∑ y : α, |p y + d y / 2|) - p x - d x / 2

def cancellationFamily : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3},
   {0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}}

def cancellationRowQ (C : Finset (Fin 4)) (x : Fin 4) : ℚ :=
  if C = {0, 1, 2} then ![1/4, 1/2, 1/4, 0] x else
  if C = {1, 2, 3} then ![0, 1/4, 1/2, 1/4] x else
  if C = {0, 2, 3} then ![1/4, 0, 1/4, 1/2] x else
  if C = {0, 1, 3} then ![1/2, 1/4, 0, 1/4] x else
    (if x ∈ C then 1 else 0) / C.card

def cancellationRow (C : Finset (Fin 4)) (x : Fin 4) : ℝ :=
  cancellationRowQ C x

/-- A directed arc records positive probability leaving a column's distinguished taxon. -/
def FlowEdge {ι : Type*} (s : ι → α) (p : ι → α → ℝ) (x y : α) : Prop :=
  ∃ j, s j = x ∧ 0 < p j y

/-- Every directed arc belongs to a strongly connected component. -/
def FlowReturn {ι : Type*} (s : ι → α) (p : ι → α → ℝ) : Prop :=
  ∀ x y, FlowEdge s p x y → Relation.ReflTransGen (FlowEdge s p) y x

def flowDenom {ι : Type*} [Fintype ι] (s : ι → α) (x : α) : ℝ :=
  1 + ∑ j, if s j = x then 1 else 0

/-- One dummy self-loop at every taxon removes empty-outdegree cases. -/
def flowTransition {ι : Type*} [Fintype ι] (s : ι → α) (p : ι → α → ℝ)
    (x y : α) : ℝ :=
  ((if x = y then 1 else 0) + ∑ j, if s j = x then p j y else 0) / flowDenom s x

def flowImbalance {ι : Type*} [Fintype ι] (s : ι → α) (p : ι → α → ℝ)
    (w : ι → ℝ) (x : α) : ℝ :=
  ∑ j, w j * ((if s j = x then 1 else 0) - p j x)

def flowCutDefect {ι : Type*} (s : ι → α) (p : ι → α → ℝ)
    (S : Finset α) (j : ι) : ℝ :=
  (if s j ∈ S then 1 else 0) - ∑ x ∈ S, p j x

/-- Lazy normalization also permits zero discrepancy columns without an exceptional case. -/
def discrepancyProbability {ι : Type*} (d : ι → α → ℝ) (s : ι → α)
    (j : ι) (x : α) : ℝ :=
  (if s j = x then 1 else 0) - d j x / (1 + d j (s j))

def clusterDifference (F : Finset (Finset α)) (C : F) (x : α) : ℝ :=
  esCoeff F C x - uniformCoeff C x

def mapFamily {β : Type*} (f : α ↪ β) (F : Finset (Finset α)) : Finset (Finset β) :=
  F.map (Finset.mapEmbedding f).toEmbedding

def triplePairs (F : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  F.filter (fun D => D.card = 2 ∧ D ⊆ C)

def pairDegree (F : Finset (Finset α)) (C : Finset α) (x : α) : ℕ :=
  ((triplePairs F C).filter (fun D => x ∈ D)).card

def TripleCenter (F : Finset (Finset α)) (C : Finset α) (x : α) : Prop :=
  x ∈ C ∧ (((triplePairs F C).card = 1 ∧ pairDegree F C x = 0) ∨
    ((triplePairs F C).card = 2 ∧ pairDegree F C x = 2))

instance (F : Finset (Finset α)) (C : Finset α) (x : α) : Decidable (TripleCenter F C x) := by
  unfold TripleCenter
  infer_instance

def rankThreeDefect (F : Finset (Finset α)) (C : Finset α) (x : α) : ℝ :=
  if C.card = 3 ∧ ((triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2) then
    ((if TripleCenter F C x then 3 else 0) - indicator C x) / 12
  else 0

/-- A finite rational table; its recurrence is checked exhaustively on three taxa. -/
def smallRowQ (F : Finset (Finset (Fin 3))) (C : Finset (Fin 3)) (x : Fin 3) : ℚ :=
  (if x ∈ C then 1 else 0) / C.card +
    if C.card = 3 ∧ ((triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2) then
      ((if TripleCenter F C x then 3 else 0) - (if x ∈ C then 1 else 0)) / 12
    else 0

end ClusterCoincidence
-- END SHARED DEFINITIONS

namespace ClusterCoincidenceChallenge
open ClusterCoincidence
variable {α β V ι : Type*} [DecidableEq α] [DecidableEq β]
variable [Fintype V] [DecidableEq V] [Fintype ι]

/-- Section 2: positive denominator. -/
theorem arity_pos {F : Finset (Finset α)} {C : Finset α} (hC : C.Nonempty) :
    0 < arity F C := by
  sorry

/-- Lemma 2.1: uniqueness. -/
theorem esCoeff_unique (F : Finset (Finset α)) (q : Finset α → α → ℝ)
    (hq : ∀ C ∈ F, ∀ x, q C x = (indicator (clean F C) x +
      ∑ D ∈ (children F C).attach, q D.1 x) / arity F C) :
    ∀ C ∈ F, ∀ x, esCoeff F C x = q C x := by
  sorry

/-- Lemma 2.1: support. -/
theorem esCoeff_support (F : Finset (Finset α)) (C : Finset α) (x : α)
    (hx : x ∉ C) : esCoeff F C x = 0 := by
  sorry

/-- Lemma 2.1: source definition. -/
theorem esCoeff_source_cases (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff F C x = if x ∉ C then 0 else
      if x ∈ clean F C then (1 : ℝ) / arity F C else
        (∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C := by
  sorry

/-- Theorem 2.2. -/
theorem coefficients_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    CoefficientsEqual F ↔ Balanced F := by
  sorry

/-- Theorem 2.3. -/
theorem positive_scores_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    (∀ w, PositiveWeights F w → ∀ x, ES F w x = FP F w x) ↔ Balanced F := by
  sorry

/-- Corollary 2.4: finite probes. -/
theorem unit_or_bump_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    (∃ x, ES F (fun _ => 1) x ≠ FP F (fun _ => 1) x) ∨
    (∃ C ∈ F, ∃ x, ES F (bump C) x ≠ FP F (bump C) x) := by
  sorry

/-- Corollary 2.4: positive witness. -/
theorem positive_score_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x, ES F w x ≠ FP F w x := by
  sorry

variable [Fintype α]

/-- Lemma 2.1: FP completeness. -/
theorem uniform_complete {C : Finset α} (hC : C.Nonempty) :
    (∑ x : α, uniformCoeff C x) = 1 := by
  sorry

/-- Lemma 2.1: ES completeness. -/
theorem es_complete {F : Finset (Finset α)} (hF : Valid F) {C : Finset α}
    (hC : C ∈ F) : (∑ x : α, esCoeff F C x) = 1 := by
  sorry

/-- Corollary 3.3 proof: zero-sum discrepancy. -/
theorem discrepancy_sum_zero {F : Finset (Finset α)} (hF : Valid F)
    (w : Finset α → ℝ) : (∑ x : α, (ES F w x - FP F w x)) = 0 := by
  sorry

/-- Lemma 3.1: FP singleton. -/
theorem uniform_singleton (y x : α) :
    uniformCoeff {y} x = if x = y then 1 else 0 := by
  sorry

/-- Lemma 3.1: ES singleton. -/
theorem es_singleton {F : Finset (Finset α)} (hF : Valid F) (y x : α) :
    esCoeff F {y} x = if x = y then 1 else 0 := by
  sorry

/-- Lemma 3.1: calibration. -/
theorem score_singletonAdjust {F : Finset (Finset α)}
    (hs : ∀ x : α, {x} ∈ F) (r : Finset α → α → ℝ)
    (hr : ∀ y x, r {y} x = if x = y then 1 else 0)
    (w : Finset α → ℝ) (a : α → ℝ) (x : α) :
    score F r (singletonAdjust w a) x = score F r w x + a x := by
  sorry

/-- Theorem 3.2: positive additions. -/
theorem calibration_positive (p d : α → ℝ) (x : α) : 0 < calibration p d x := by
  sorry

/-- Corollary 3.3 proof: a discrepancy gap. -/
theorem exists_gap_of_zero_sum [Nonempty α] (d : α → ℝ)
    (hz : (∑ x : α, d x) = 0) (hne : ∃ x, d x ≠ 0) :
    ∃ x y, d y < d x := by
  sorry

/-- Theorem 3.2. -/
theorem calibrated_reversal {F : Finset (Finset α)} (hF : Valid F)
    (hs : ∀ x : α, {x} ∈ F) (w : Finset α → ℝ) (hw : PositiveWeights F w)
    (x y : α) (hg : ES F w y - FP F w y < ES F w x - FP F w x) :
    let v := singletonAdjust w (calibration (FP F w) (fun z => ES F w z - FP F w z))
    PositiveWeights F v ∧ FP F v x < FP F v y ∧ ES F v y < ES F v x := by
  sorry

/-- Corollary 3.3: reversal. -/
theorem positive_ranking_reversal [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x y, FP F w x < FP F w y ∧ ES F w y < ES F w x := by
  sorry

/-- Corollary 3.3: equivalence. -/
theorem universal_rankings_iff_balanced [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) :
    (∀ w, PositiveWeights F w → SameRanking (FP F w) (ES F w)) ↔ Balanced F := by
  sorry

/-- Proposition 4.1: validity. -/
theorem cancellation_valid : Valid cancellationFamily := by
  sorry

/-- Proposition 4.1: singletons. -/
theorem cancellation_singletons (x : Fin 4) : {x} ∈ cancellationFamily := by
  sorry

/-- Proposition 4.1: rational recurrence certificate. -/
theorem cancellation_recurrenceQ : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRowQ C x = ((if x ∈ clean cancellationFamily C then (1 : ℚ) else 0) +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRowQ D.1 x) /
        arity cancellationFamily C := by
  sorry

/-- Proposition 4.1: real recurrence certificate. -/
theorem cancellation_recurrence : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRow C x = (indicator (clean cancellationFamily C) x +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRow D.1 x) /
        arity cancellationFamily C := by
  sorry

/-- Proposition 4.1: actual coefficients. -/
theorem cancellation_coefficients (C : Finset (Fin 4)) (hC : C ∈ cancellationFamily)
    (x : Fin 4) : esCoeff cancellationFamily C x = cancellationRow C x := by
  sorry

/-- Proposition 4.1: equal scores. -/
theorem cancellation_scores (x : Fin 4) :
    FP cancellationFamily (fun _ => 1) x = 3 ∧
    ES cancellationFamily (fun _ => 1) x = 3 := by
  sorry

/-- Proposition 4.1: local failure. -/
theorem cancellation_not_balanced : ¬ Balanced cancellationFamily := by
  sorry

/-- Lemma 5.1: nonnegative stationary vector. -/
theorem stochastic_nonnegative_stationary [Nonempty V] (P : Matrix V V ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ (∀ i, ∑ j, P j i * v j = v i) := by
  sorry

/-- Lemma 5.1: restriction and zero extension. -/
theorem stationary_on_closed_set (P : Matrix V V ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (S : Set V) (hS : S.Nonempty)
    (hclosed : ∀ i ∈ S, ∀ j, 0 < P i j → j ∈ S) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
      (∀ i, ∑ j, P j i * v j = v i) ∧ (∀ i ∉ S, v i = 0) := by
  sorry

/-- Lemma 5.1: positive stationary vector. -/
theorem stochastic_positive_stationary [Nonempty V] (P : Matrix V V ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (hreturn : ∀ i j, 0 < P i j →
      Relation.ReflTransGen (fun x y => 0 < P x y) j i) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ (∀ i, ∑ j, P j i * v j = v i) := by
  sorry

/-- Theorem 5.2: positive weight construction. -/
theorem stationary_gives_flow (s : ι → V) (p : ι → V → ℝ) (v : V → ℝ)
    (hv : ∀ x, 0 < v x)
    (hs : ∀ y, ∑ x, flowTransition s p x y * v x = v y) :
    (∀ j, 0 < v (s j) / flowDenom s (s j)) ∧
      (∀ y, flowImbalance s p (fun j => v (s j) / flowDenom s (s j)) y = 0) := by
  sorry

/-- Theorem 5.2: separating-cut identity. -/
theorem flow_cut_sum (s : ι → V) (p : ι → V → ℝ) (w : ι → ℝ) (S : Finset V) :
    (∑ x ∈ S, flowImbalance s p w x) = ∑ j, w j * flowCutDefect s p S j := by
  sorry

/-- Theorem 5.2: separating-cut certificate. -/
theorem no_return_cut (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hn : ∀ j, ∑ x, p j x = 1)
    {a b : V} (hab : FlowEdge s p a b)
    (hback : ¬ Relation.ReflTransGen (FlowEdge s p) b a) :
    ∃ S : Finset V, (∀ j, flowCutDefect s p S j ≤ 0) ∧
      ∃ j, flowCutDefect s p S j < 0 := by
  sorry

/-- Theorem 5.2: graph characterization. -/
theorem positive_flow_iff_return [Nonempty V] (s : ι → V) (p : ι → V → ℝ)
    (hp : ∀ j x, 0 ≤ p j x) (hn : ∀ j, ∑ x, p j x = 1) :
    (∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ ∀ x, flowImbalance s p w x = 0) ↔
      FlowReturn s p := by
  sorry

/-- Corollary 5.3: probability normalization. -/
theorem discrepancy_probability (d : ι → V → ℝ) (s : ι → V)
    (hz : ∀ j, ∑ x, d j x = 0) (hpos : ∀ j, 0 ≤ d j (s j))
    (hother : ∀ j x, x ≠ s j → d j x ≤ 0) :
    (∀ j x, 0 ≤ discrepancyProbability d s j x) ∧
      (∀ j, ∑ x, discrepancyProbability d s j x = 1) := by
  sorry

/-- Corollary 5.3: generic zero-sum discrepancy columns. -/
theorem one_source_cancellation_iff [Nonempty V] (d : ι → V → ℝ) (s : ι → V)
    (hz : ∀ j, ∑ x, d j x = 0) (hpos : ∀ j, 0 ≤ d j (s j))
    (hother : ∀ j x, x ≠ s j → d j x ≤ 0) :
    (∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ ∀ x, (∑ j, w j * d j x) = 0) ↔
      FlowReturn s (discrepancyProbability d s) := by
  sorry

/-- Corollary 5.3: literal FP/ES zero sums. -/
theorem cluster_difference_complete (F : Finset (Finset V)) (hF : Valid F) (C : F) :
    (∑ x : V, clusterDifference F C x) = 0 := by
  sorry

/-- Corollary 5.3: literal weighted-score bridge. -/
theorem score_difference_subtype (F : Finset (Finset V)) (w : Finset V → ℝ) (x : V) :
    (∑ C : F, w C * clusterDifference F C x) = ES F w x - FP F w x := by
  sorry

/-- Corollary 5.3: original FP/ES indices. -/
theorem cluster_one_source_iff [Nonempty V] (F : Finset (Finset V)) (hF : Valid F)
    (s : F → V) (hpos : ∀ C, 0 ≤ clusterDifference F C (s C))
    (hother : ∀ C x, x ≠ s C → clusterDifference F C x ≤ 0) :
    (∃ w : Finset V → ℝ, PositiveWeights F w ∧ ∀ x, ES F w x = FP F w x) ↔
      FlowReturn s (discrepancyProbability (clusterDifference F) s) := by
  sorry

/-- Theorem 6.1: injective transport of the actual recursion. -/
theorem esCoeff_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff (mapFamily f F) (C.map f) (f x) = esCoeff F C x := by
  sorry

/-- Theorem 6.1: restriction of the actual recursion. -/
theorem esCoeff_congr_below (F G : Finset (Finset α)) (C : Finset α)
    (h : ∀ D, D ⊆ C → (D ∈ F ↔ D ∈ G)) (x : α) :
    esCoeff F C x = esCoeff G C x := by
  sorry

/-- Theorem 6.1: finite rational recurrence certificate. -/
theorem small_recurrenceQ : ∀ F : Finset (Finset (Fin 3)), Valid F →
    ∀ C ∈ F, ∀ x, smallRowQ F C x =
      ((if x ∈ clean F C then (1 : ℚ) else 0) +
        ∑ D ∈ (children F C).attach, smallRowQ F D.1 x) / arity F C := by
  sorry

/-- Theorem 6.1: finite-model coefficients. -/
theorem small_coefficients (F : Finset (Finset (Fin 3))) (hF : Valid F)
    (C : Finset (Fin 3)) (hC : C ∈ F) (x : Fin 3) :
    esCoeff F C x = uniformCoeff C x + rankThreeDefect F C x := by
  sorry

/-- Corollary 6.2: finite sign certificate. -/
theorem small_sign_pattern : ∀ F : Finset (Finset (Fin 3)), Valid F → ∀ C ∈ F,
    (∀ x, smallRowQ F C x - (if x ∈ C then (1 : ℚ) else 0) / C.card = 0) ∨
    ∃ s ∈ C, 0 < smallRowQ F C s - (if s ∈ C then (1 : ℚ) else 0) / C.card ∧
      ∀ x, x ≠ s → smallRowQ F C x - (if x ∈ C then (1 : ℚ) else 0) / C.card ≤ 0 := by
  sorry

/-- Theorem 6.1: finite center certificate. -/
theorem small_center_exists : ∀ F : Finset (Finset (Fin 3)), Valid F → ∀ C ∈ F,
    C.card = 3 → ((triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2) →
    ∃ x, TripleCenter F C x := by
  sorry

/-- Theorem 6.1: arbitrary ambient taxon sets. -/
theorem three_taxon_model (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card ≤ 3) :
    ∃ (g : C ↪ Fin 3) (G : Finset (Finset (Fin 3))) (D : Finset (Fin 3)),
      Valid G ∧ D ∈ G ∧ D = Finset.univ.map g ∧ C.card = D.card ∧
      (triplePairs F C).card = (triplePairs G D).card ∧
      ∀ x : C,
        esCoeff F C x = esCoeff G D (g x) ∧
        uniformCoeff C x = uniformCoeff D (g x) ∧
        rankThreeDefect F C x = rankThreeDefect G D (g x) ∧
        (TripleCenter F C x ↔ TripleCenter G D (g x)) := by
  sorry

/-- Theorem 6.1: literal rank-three coefficient formula. -/
theorem rank_three_coefficients (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card ≤ 3) (x : α) :
    esCoeff F C x = uniformCoeff C x + rankThreeDefect F C x := by
  sorry

/-- Corollary 6.2: one-source class inclusion. -/
theorem rank_three_one_source [Nonempty α] (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card ≤ 3) :
    ∃ s : α, 0 ≤ esCoeff F C s - uniformCoeff C s ∧
      ∀ x, x ≠ s → esCoeff F C x - uniformCoeff C x ≤ 0 := by
  sorry

/-- Theorem 6.1: actual structural center. -/
theorem rank_three_center_exists (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card = 3)
    (hp : (triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2) :
    ∃ x, TripleCenter F C x := by
  sorry

/-- Theorem 6.1: all fixed real weights. -/
theorem rank_three_weighted_discrepancy (F : Finset (Finset α)) (hF : Valid F)
    (hrank : ∀ C ∈ F, C.card ≤ 3) (w : Finset α → ℝ) (x : α) :
    ES F w x - FP F w x = ∑ C ∈ F, w C * rankThreeDefect F C x := by
  sorry

/-- Corollary 6.2: source is the actual triple center. -/
theorem rank_three_source_center [Nonempty α] (F : Finset (Finset α)) (hF : Valid F)
    (C : Finset α) (hC : C ∈ F) (hc : C.card = 3)
    (hp : (triplePairs F C).card = 1 ∨ (triplePairs F C).card = 2)
    (s : α) (hs : ∀ x, x ≠ s → esCoeff F C x - uniformCoeff C x ≤ 0) :
    TripleCenter F C s := by
  sorry

/-- Corollary 6.2: simultaneous source choices. -/
theorem rank_three_sources [Nonempty α] (F : Finset (Finset α)) (hF : Valid F)
    (hrank : ∀ C ∈ F, C.card ≤ 3) :
    ∃ s : F → α, (∀ C, 0 ≤ clusterDifference F C (s C)) ∧
      (∀ C x, x ≠ s C → clusterDifference F C x ≤ 0) := by
  sorry

/-- Corollary 6.2: positive fixed-weight characterization. -/
theorem rank_three_positive_coincidence [Fintype α] [Nonempty α]
    (F : Finset (Finset α)) (hF : Valid F) (hrank : ∀ C ∈ F, C.card ≤ 3) :
    ∃ s : F → α, (∀ C, 0 ≤ clusterDifference F C (s C)) ∧
      (∀ C x, x ≠ s C → clusterDifference F C x ≤ 0) ∧
      ((∃ w : Finset α → ℝ, PositiveWeights F w ∧ ∀ x, ES F w x = FP F w x) ↔
        FlowReturn s (discrepancyProbability (clusterDifference F) s)) := by
  sorry

end ClusterCoincidenceChallenge
