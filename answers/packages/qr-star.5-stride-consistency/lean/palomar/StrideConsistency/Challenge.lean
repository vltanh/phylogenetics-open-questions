module
public import Mathlib

@[expose] public section
open Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

-- BEGIN SHARED DEFINITIONS
namespace StrideConsistency

inductive Tree (α : Type*) where
  | tip : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree
variable {α : Type*} [DecidableEq α]

def taxa : Tree α → Finset α
  | .tip a => {a}
  | .fork l r => l.taxa ∪ r.taxa

def clades : Tree α → Finset (Finset α)
  | .tip a => {{a}}
  | .fork l r => insert (l.taxa ∪ r.taxa) (l.clades ∪ r.clades)

def Valid : Tree α → Prop
  | .tip _ => True
  | .fork l r => l.Valid ∧ r.Valid ∧ Disjoint l.taxa r.taxa

def blocks (s : Tree α) : Finset (Finset α) :=
  insert s.taxa (s.clades ∪ s.clades.image (fun C => s.taxa \ C))

def childTaxa : Tree α → List (Finset α)
  | .tip a => [{a}]
  | .fork l r => [l.taxa, r.taxa]

def frontier : Tree α → List (Finset α)
  | .tip a => [{a}]
  | .fork l r => l.childTaxa ++ r.childTaxa

def tips : Tree α → ℕ
  | .tip _ => 1
  | .fork l r => l.tips + r.tips

def innerNodes : Tree α → ℕ
  | .tip _ => 0
  | .fork l r => l.innerNodes + r.innerNodes + 1

end Tree

inductive TimedTree where
  | tip : ℝ → TimedTree
  | fork : ℝ → TimedTree → TimedTree → TimedTree

namespace TimedTree

def tips : TimedTree → ℕ
  | .tip _ => 1
  | .fork _ l r => l.tips + r.tips

def length : TimedTree → ℝ
  | .tip t => t
  | .fork t l r => t + l.length + r.length

def height : TimedTree → ℝ
  | .tip t => t
  | .fork t l r => t + max l.height r.height

def Nonnegative : TimedTree → Prop
  | .tip t => 0 ≤ t
  | .fork t l r => 0 ≤ t ∧ l.Nonnegative ∧ r.Nonnegative

end TimedTree

variable {α : Type*} [DecidableEq α]

/-- A literal genealogy obtained by speciations and any finite number of duplications,
    without losses. Repeated tip labels are different gene copies of the same species. -/
inductive NoLoss : Tree α → Tree α → Prop where
  | tip (a : α) : NoLoss (.tip a) (.tip a)
  | speciate {s₁ s₂ g₁ g₂} : NoLoss s₁ g₁ → NoLoss s₂ g₂ →
      NoLoss (.fork s₁ s₂) (.fork g₁ g₂)
  | duplicate {s g₁ g₂} : NoLoss s g₁ → NoLoss s g₂ →
      NoLoss s (.fork g₁ g₂)

/-- The parent-directed component before/after an ancestral duplication. -/
def Outside (U C O : Finset α) : Prop := O = U \ C ∨ O = U

/-- Cardinality-minimal species-tree block containing the observed species set.
    This allows all ties, as does the inspected STRIDE implementation. -/
def MinimumBlock (blocks : Finset (Finset α)) (observed B : Finset α) : Prop :=
  B ∈ blocks ∧ observed ⊆ B ∧
    ∀ C ∈ blocks, observed ⊆ C → B.card ≤ C.card

/-- A necessary condition for every nonterminal STRIDE duplication call.
    Singleton calls have zero conflict cost. -/
def PairCall (blocks : Finset (Finset α)) (U X Y B : Finset α) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ B ≠ U ∧
    MinimumBlock blocks X B ∧ MinimumBlock blocks Y B

def LocalCall (blocks : Finset (Finset α)) (U O X Y B : Finset α) : Prop :=
  PairCall blocks U X Y B ∨ PairCall blocks U X O B ∨
    PairCall blocks U Y O B

def HitsFrontier (expected observed : Tree α) : Prop :=
  ∀ C ∈ expected.frontier, (C ∩ observed.taxa).Nonempty

def FirstSplitMatches : Tree α → Tree α → Prop
  | .tip a, g => g.taxa ⊆ {a}
  | .fork a b, .fork x y =>
      (x.taxa ⊆ a.taxa ∧ y.taxa ⊆ b.taxa) ∨
      (x.taxa ⊆ b.taxa ∧ y.taxa ⊆ a.taxa)
  | .fork _ _, .tip _ => False

/-- The nonterminal local test requires a common minimum block, expected grandchild
    occupancy, and the matching child split in both duplicate subtrees. -/
def StrongPairCall (blocks : Finset (Finset α)) (U : Finset α)
    (expected x y : Tree α) : Prop :=
  1 < x.taxa.card ∧ 1 < y.taxa.card ∧
    PairCall blocks U x.taxa y.taxa expected.taxa ∧
    HitsFrontier expected x ∧ HitsFrontier expected y ∧
    FirstSplitMatches expected x ∧ FirstSplitMatches expected y

/-- All possible local calls on the literal genealogy, with the outside component
    propagated through every edge. Suppressing the degree-two root adds no call. -/
inductive Detected (blocks : Finset (Finset α)) (U : Finset α) :
    Finset α → Tree α → Finset α → Prop where
  | here {O l r B} : LocalCall blocks U O l.taxa r.taxa B →
      Detected blocks U O (.fork l r) B
  | left {O l r B} : Detected blocks U (O ∪ r.taxa) l B →
      Detected blocks U O (.fork l r) B
  | right {O l r B} : Detected blocks U (O ∪ l.taxa) r B →
      Detected blocks U O (.fork l r) B

def BlocksCover (blocks : Finset (Finset α)) (U : Finset α) (s : Tree α) : Prop :=
  U ∈ blocks ∧ ∀ C ∈ s.clades, C ∈ blocks ∧ U \ C ∈ blocks

/-- The duplicated block intersects both sides of the proposed root edge. -/
def Straddles (U R C : Finset α) : Prop := ¬C ⊆ R ∧ ¬C ⊆ U \ R

instance (U R C : Finset α) : Decidable (Straddles U R C) := by
  unfold Straddles
  infer_instance

def score (U R : Finset α) : List (Finset α) → ℕ
  | [] => 0
  | C :: cs => (if Straddles U R C then 1 else 0) + score U R cs

def SameRoot (U A R : Finset α) : Prop := R = A ∨ R = U \ A

def RootSplit (U R : Finset α) : Prop := R.Nonempty ∧ R ⊆ U ∧ R ≠ U

def SoundCalls (s : Tree α) (calls : List (Finset α)) : Prop :=
  ∀ C ∈ calls, C ∈ s.clades ∧ C ≠ s.taxa

def RootWitnesses (A B : Finset α) (calls : List (Finset α)) : Prop :=
  (1 < A.card → A ∈ calls) ∧ (1 < B.card → B ∈ calls)

/-- A compact description of the scalar quantities in the positive-loss bound. -/
noncomputable def secondMomentBound (n Λ H : ℝ) : ℝ := n^2 * (2 * Real.exp (2*Λ*H) - Real.exp (Λ*H))

def countConstant (n : ℝ) : ℝ := 12*n

noncomputable def witnessBound (b Λ ρ L : ℝ) : ℝ := b * Real.exp (-2*(Λ+ρ)*L)

noncomputable def lossBudget (n Λ ρ H : ℝ) : ℝ :=
  countConstant n * ρ * H * secondMomentBound n Λ H

noncomputable def margin (n b Λ ρ H L : ℝ) : ℝ :=
  witnessBound b Λ ρ L - lossBudget n Λ ρ H

noncomputable def lossRadius (n b Λ H L : ℝ) : ℝ :=
  min Λ (b * Real.exp (-4*Λ*L) /
    (2 * countConstant n * H * secondMomentBound n Λ H))

/-- Canonical caterpillar, balanced and pseudo-caterpillar ADR classes.
    The coordinates are zero-based in Table 5 order. -/
def qrClasses (s : Fin 3) : List (List (Fin 15)) :=
  if s = 0 then [[0],[1],[2],[3,12],[4,11],[5,8],[6,7,9,10,13,14]]
  else if s = 1 then [[0],[1,2],[3,12],[4,5,8,11],[6,7,9,10,13,14]]
  else [[0],[1,2],[3,12],[7,10],[4,5,6,8,9,11,13,14]]

def qrArrows (s : Fin 3) : List (ℕ × ℕ) :=
  if s = 0 then [(0,1),(0,3),(1,4),(3,4),(4,6),(2,1),(2,5),(5,4)]
  else if s = 1 then [(0,1),(0,2),(1,3),(2,3),(3,4)]
  else [(0,1),(0,2),(0,3),(1,4),(2,4),(3,4)]

abbrev QRPair := Fin 15 × Fin 15

/-- Each pair charges a positive excess of the second entry over the first.
    Both orientations within a class give the absolute difference. -/
def qrPairs (s : Fin 3) : List QRPair :=
  let c := qrClasses s
  c.flatMap (fun b => b.product b) ++
    (qrArrows s).flatMap (fun e => (c.getD e.1 []).product (c.getD e.2 []))

/-- The unique label outside the cherries, in alphabetical order from zero. -/
def qrMiddle (i : Fin 15) : Fin 5 :=
  [2,3,4,1,3,4,1,2,4,1,2,3,0,0,0].getD i.val 0

/-- Units of 1/90. Profiles 0 to 4 specify the singleton label.
    Profile 5 has a forced de cherry with exchangeable abc. Profile 6 is uniform. -/
def qrUnits (p : Fin 7) (i : Fin 15) : ℕ :=
  if p = 6 then 6
  else if p = 5 then (if i = 0 ∨ i = 3 ∨ i = 12 then 30 else 0)
  else if (qrMiddle i).val = p.val then 10 else 5

def qrTrue (s : Fin 3) (p : Fin 7) : Prop :=
  p = 6 ∨ (s = 0 ∧ p = 4) ∨ (s = 1 ∧ p = 5) ∨ (s = 2 ∧ p = 2)

def qrWrong (s : Fin 3) (p : Fin 7) : Prop :=
  p.val < 5 ∧ ¬ qrTrue s p

def qrWeights (s : Fin 3) (w : QRPair → ℝ) : Prop :=
  ∀ z ∈ qrPairs s, 1/8 ≤ w z ∧ w z ≤ 2

noncomputable def qrCost (s : Fin 3) (w : QRPair → ℝ) (x : Fin 15 → ℝ) : ℝ :=
  ((qrPairs s).map fun z => w z * max 0 (x z.2 - x z.1)).sum

def qrNear (p : Fin 7) (A ε : ℝ) (x : Fin 15 → ℝ) : Prop :=
  ∀ i, |x i - A * qrUnits p i / 90| ≤ ε

noncomputable def qrMean {Ω : Type*} (X : Fin 15 → ℕ → Ω → ℝ)
    (m : ℕ) (ω : Ω) (i : Fin 15) : ℝ :=
  (∑ j ∈ Finset.range m, X i j ω) / (m : ℝ)

end StrideConsistency
-- END SHARED DEFINITIONS

namespace StrideConsistencyChallenge
open StrideConsistency
variable {α : Type*} [DecidableEq α]

/-- Lemma 1. Independent proof target. -/
theorem noLoss_detected_clade {s g : StrideConsistency.Tree α} (valid : s.Valid)
    (history : NoLoss s g) {B : Finset α}
    (call : Detected s.blocks s.taxa ∅ g B) : B ∈ s.clades := by
  sorry

/-- Lemma 1, list form. Independent proof target. -/
theorem noLoss_sound_calls {s g : StrideConsistency.Tree α} (valid : s.Valid) (history : NoLoss s g)
    (calls : List (Finset α))
    (actual : ∀ C ∈ calls, Detected s.blocks s.taxa ∅ g C) : SoundCalls s calls := by
  sorry

/-- Lemma 2. Independent proof target. -/
theorem isolated_duplication_strong {a b : StrideConsistency.Tree α}
    (valid : (StrideConsistency.Tree.fork a b).Valid) (ha : 1 < a.taxa.card) :
    StrongPairCall (StrideConsistency.Tree.fork a b).blocks (StrideConsistency.Tree.fork a b).taxa a a a := by
  sorry

/-- Theorem 3. Independent proof target. -/
theorem root_certificate_edges_iff {a b : StrideConsistency.Tree α} (valid : (StrideConsistency.Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls) :
    RootWitnesses a.taxa b.taxa calls ↔
      ∀ R ∈ (StrideConsistency.Tree.fork a b).blocks, RootSplit (StrideConsistency.Tree.fork a b).taxa R →
        (score (StrideConsistency.Tree.fork a b).taxa R calls = 0 ↔ R = a.taxa ∨ R = b.taxa) := by
  sorry

/-- Lemma 4. Independent proof target. -/
theorem robust_batch {U A R : Finset α} {good bad : List (Finset α)} {W E : ℕ}
    (true_good : score U A good = 0) (wrong_good : W ≤ score U R good)
    (true_bad : score U A bad ≤ E) (gap : E < W) :
    score U A (good ++ bad) < score U R (good ++ bad) := by
  sorry

/-- Lemma 5(a). Independent proof target. -/
theorem detector_count_bound {s g : StrideConsistency.Tree α} (valid : s.Valid)
    (accepted : Finset (Fin g.innerNodes × Fin 3 × {B // B ∈ s.blocks})) :
    accepted.card ≤ 12*s.taxa.card*g.tips := by
  sorry

/-- Lemma 5(b). Independent proof target. -/
theorem length_le_time_mul_tips (g : TimedTree) (nonnegative : g.Nonnegative)
    {H : ℝ} (time : g.height ≤ H) : g.length ≤ H*g.tips := by
  sorry

/-- Lemma 6. Independent proof target. -/
theorem total_count_second_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (N : ι → Ω → ℝ) {q : ℝ}
    (square : ∀ i, MemLp (N i) 2 μ)
    (moments : ∀ i, (∫ ω, (N i ω)^2 ∂μ) ≤ q) :
    (∫ ω, (∑ i, N i ω)^2 ∂μ) ≤ (Fintype.card ι : ℝ)^2*q := by
  sorry

/-- Lemma 7(a). Independent proof target. -/
theorem poisson_weighted_error {C ρ H N B : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hN : 0 ≤ N) (length : B ≤ H*N) :
    C*N*(1-Real.exp (-ρ*B)) ≤ C*ρ*H*N^2 := by
  sorry

/-- Lemma 7(b). Independent proof target. -/
theorem integrated_loss_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N B : Ω → ℝ} {C ρ H Q : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hH : 0 ≤ H)
    (hN : ∀ ω, 0 ≤ N ω) (length : ∀ ω, B ω ≤ H*N ω)
    (intN : Integrable (fun ω => (N ω)^2) μ)
    (intE : Integrable (fun ω => C*N ω*(1-Real.exp (-ρ*B ω))) μ)
    (moment : (∫ ω, (N ω)^2 ∂μ) ≤ Q) :
    (∫ ω, C*N ω*(1-Real.exp (-ρ*B ω)) ∂μ) ≤ C*ρ*H*Q := by
  sorry

/-- Lemma 8(a). Independent proof target. -/
theorem pointwise_score_gap {α : Type*} [DecidableEq α] {a b : StrideConsistency.Tree α}
    (valid : (StrideConsistency.Tree.fork a b).Valid) (calls : List (Finset α))
    (R : Finset α) (loss witness : Prop) {E : ℝ}
    (loss_free : ¬loss → SoundCalls (.fork a b) calls)
    (witness_good : witness → ¬loss)
    (witness_call : witness → ∃ C ∈ calls, Straddles (StrideConsistency.Tree.fork a b).taxa R C)
    (budget : (score (StrideConsistency.Tree.fork a b).taxa a.taxa calls:ℝ) ≤ E) :
    (if witness then (1:ℝ) else 0) - (if loss then E else 0) ≤
      (score (StrideConsistency.Tree.fork a b).taxa R calls:ℝ) - score (StrideConsistency.Tree.fork a b).taxa a.taxa calls := by
  sorry

/-- Lemma 8(b). Independent proof target. -/
theorem positive_loss_expected_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D W E : Ω → ℝ} {n b Λ ρ H L : ℝ}
    (intD : Integrable D μ) (intW : Integrable W μ) (intE : Integrable E μ)
    (pointwise : ∀ ω, W ω-E ω ≤ D ω)
    (witness : witnessBound b Λ ρ L ≤ ∫ ω, W ω ∂μ)
    (errors : (∫ ω, E ω ∂μ) ≤ lossBudget n Λ ρ H) :
    margin n b Λ ρ H L ≤ ∫ ω, D ω ∂μ := by
  sorry

/-- Theorem 9(a). Independent proof target. -/
theorem loss_radius_pos {n b Λ H L : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hΛ : 0 < Λ) (hH : 0 < H) : 0 < lossRadius n b Λ H L := by
  sorry

/-- Theorem 9(b). Independent proof target. -/
theorem explicit_margin_lower_bound {n b Λ ρ H L : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hΛ : 0 < Λ) (hH : 0 < H)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (small : ρ ≤ lossRadius n b Λ H L) :
    b * Real.exp (-4*Λ*L) / 2 ≤ margin n b Λ ρ H L := by
  sorry

/-- Theorem 10. Independent proof target. -/
theorem all_roots_error_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → ℕ → Ω → ℝ)
    {δ V : ℝ} (hδ : 0 < δ)
    (square : ∀ r i, MemLp (X r i) 2 μ)
    (independent : ∀ r, Pairwise (fun i j => IndepFun (X r i) (X r j) μ))
    (means : ∀ r i, δ ≤ ∫ ω, X r i ω ∂μ)
    (variances : ∀ r i, ProbabilityTheory.variance (X r i) μ ≤ V)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | ∃ r, (∑ i ∈ Finset.range m, X r i ω) ≤ 0} ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (V/((m:ℝ)*δ^2)) := by
  sorry

/-- Theorem 11. Independent proof target. -/
theorem iid_scores_eventually_unique {Ω ι α : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq α] (μ : Measure Ω)
    (U A : Finset α) (roots : ι → Finset α) (calls : ℕ → Ω → List (Finset α))
    (integrable : ∀ r, Integrable
      (fun ω => (score U (roots r) (calls 0 ω):ℝ) - score U A (calls 0 ω)) μ)
    (independent : ∀ r, Pairwise (fun i j => IndepFun
      (fun ω => (score U (roots r) (calls i ω):ℝ) - score U A (calls i ω))
      (fun ω => (score U (roots r) (calls j ω):ℝ) - score U A (calls j ω)) μ))
    (identical : ∀ r i, IdentDistrib
      (fun ω => (score U (roots r) (calls i ω):ℝ) - score U A (calls i ω))
      (fun ω => (score U (roots r) (calls 0 ω):ℝ) - score U A (calls 0 ω)) μ μ)
    (positive : ∀ r, 0 < ∫ ω,
      ((score U (roots r) (calls 0 ω):ℝ) - score U A (calls 0 ω)) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ r,
      (∑ i ∈ Finset.range m, (score U A (calls i ω):ℝ)) <
        ∑ i ∈ Finset.range m, (score U (roots r) (calls i ω):ℝ) := by
  sorry

/-- Lemma 12. Independent proof target. -/
theorem qr_table_true (s : Fin 3) (p : Fin 7) (ht : qrTrue s p) :
    ∀ z ∈ qrPairs s, qrUnits p z.2 ≤ qrUnits p z.1 := by
  sorry

/-- Lemma 12. Independent proof target. -/
theorem qr_table_wrong (s : Fin 3) (p : Fin 7) (hw : qrWrong s p) :
    ∃ z ∈ qrPairs s, qrUnits p z.1 + 5 ≤ qrUnits p z.2 := by
  sorry

/-- Lemma 12. Independent proof target. -/
theorem qr_table_size (s : Fin 3) : (qrPairs s).length ≤ 225 := by
  sorry

/-- Lemma 12. Independent proof target. -/
theorem qr_profile_total (p : Fin 7) : (∑ i : Fin 15, qrUnits p i) = 90 := by
  sorry

/-- Lemma 13. Independent proof target. -/
theorem qr_forced_cherry (s : Fin 3) (i j : Fin 15)
    (hcase : (i = 3 ∧ j = 12) ∨ (s = 1 ∧ i = 1 ∧ j = 2))
    (w : QRPair → ℝ) (x : Fin 15 → ℝ) (hx : ∀ t, 0 ≤ x t)
    (hs : ∀ t, t ≠ 0 → t ≠ i → t ≠ j → x t = 0) :
    qrCost s w x =
      w (i,j) * max 0 (x j - x i) + w (j,i) * max 0 (x i - x j) +
      w (0,i) * max 0 (x i - x 0) + w (0,j) * max 0 (x j - x 0) := by
  sorry

/-- Lemma 14. Independent proof target. -/
theorem qr_caterpillar_rival (w : QRPair → ℝ) (x : Fin 15 → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hs : ∀ t, t ≠ 0 → t ≠ 1 → t ≠ 2 → x t = 0) :
    qrCost 0 w x = w (0,1) * max 0 (x 1 - x 0) +
      w (2,1) * max 0 (x 1 - x 2) := by
  sorry

/-- Lemma 14. Independent proof target. -/
theorem qr_strict_failure (x y z a b : ℝ) (ha : 0 < a) (hb : 1/2 ≤ b) (h : y < z) :
    max 0 (y-x) < a * max 0 (z-y) + a * max 0 (y-z) +
      b * max 0 (y-x) + b * max 0 (z-x) := by
  sorry

/-- Lemma 14. Independent proof target. -/
theorem qr_rival_sum (x y z b : ℝ) (hb : 1/2 ≤ b) (h : y ≠ z) :
    (max 0 (y-x) + max 0 (y-z)) + (max 0 (z-x) + max 0 (z-y)) <
      2 * (max 0 (z-y) + max 0 (y-z) + b * max 0 (y-x) + b * max 0 (z-x)) := by
  sorry

/-- Lemma 15. Independent proof target. -/
theorem qr_upper {s : Fin 3} {p : Fin 7} {w : QRPair → ℝ} {x : Fin 15 → ℝ}
    {A ε : ℝ} (ha : 0 ≤ A) (he : 0 ≤ ε) (ht : qrTrue s p) (hw : qrWeights s w)
    (hm : qrNear p A ε x) : qrCost s w x ≤ 900 * ε := by
  sorry

/-- Lemma 15. Independent proof target. -/
theorem qr_nonnegative {s : Fin 3} {w : QRPair → ℝ} (hw : qrWeights s w)
    (x : Fin 15 → ℝ) : 0 ≤ qrCost s w x := by
  sorry

/-- Lemma 15. Independent proof target. -/
theorem qr_lower {s : Fin 3} {p : Fin 7} {w : QRPair → ℝ} {x : Fin 15 → ℝ}
    {A ε : ℝ} (ha : 0 ≤ A) (ht : qrWrong s p) (hw : qrWeights s w)
    (hm : qrNear p A ε x) : (A/18 - 2*ε)/8 ≤ qrCost s w x := by
  sorry

/-- Lemma 16. Independent proof target. -/
theorem qr_rising (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    HasSum (fun j : ℕ => a * (1-a)^j * (j+1).ascFactorial k)
      ((k.factorial : ℝ)/a^k) := by
  sorry

/-- Lemma 16. Independent proof target. -/
theorem qr_falling (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    HasSum (fun j : ℕ => a * (1-a)^j * j.descFactorial k)
      ((k.factorial : ℝ)*(1-a)^k/a^k) := by
  sorry

/-- Lemma 16. Independent proof target. -/
theorem qr_raw_upper (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    (∑' j : ℕ, a * (1-a)^j * ((j:ℝ)+1)^k) ≤ (k.factorial : ℝ)/a^k := by
  sorry

/-- Lemma 16. Independent proof target. -/
theorem qr_clean_lower (k m : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    ((k.factorial : ℝ)/a^k) * (1 - (k + (k+1:ℝ)*m)*a) ≤
      ∑' j : ℕ, a * (1-a)^j * (j+1).descFactorial k *
        (1-a^2)^(m*(j+1)-k) := by
  sorry

/-- Lemma 17. Independent proof target. -/
theorem qr_envelope {p : Fin 7} {A G ε : ℝ} {x : Fin 15 → ℝ}
    (hg : A - ε ≤ G) (ha : G ≤ A)
    (hx : ∀ i, G * qrUnits p i / 90 ≤ x i ∧ x i ≤ G * qrUnits p i / 90 + (A-G)) :
    qrNear p A ε x := by
  sorry

/-- Lemma 17. Independent proof target. -/
theorem qr_product {A B G H u v : ℝ}
    (ha : 0 ≤ A) (hu : 0 ≤ u)
    (hg : A * (1-u) ≤ G) (hh : B * (1-v) ≤ H) (hh' : 0 ≤ H) (hhb : H ≤ B) :
    A * B * (1-u-v) ≤ G * H := by
  sorry

/-- Lemma 17. Independent proof target. -/
theorem qr_normalized {x : Fin 15 → ℝ} (h : ∑ i, x i ≠ 0) :
    ContinuousAt (fun y : Fin 15 → ℝ => fun i => y i / ∑ j, y j) x := by
  sorry

/-- Lemma 18. Independent proof target. -/
theorem qr_separation {κ : Type*} [Fintype κ] (s t : κ → Fin 3)
    (w v : κ → QRPair → ℝ) (x y : κ → Fin 15 → ℝ)
    (p : κ → Fin 7) (A : κ → ℝ) {ε : ℝ}
    (he : 0 ≤ ε) (ha : ∀ q, 0 ≤ A q)
    (hw : ∀ q, qrWeights (s q) (w q)) (hv : ∀ q, qrWeights (t q) (v q))
    (ht : ∀ q, qrTrue (s q) (p q)) (hm : ∀ q, qrNear (p q) (A q) ε (x q))
    (q : κ) (r : Fin 7) (hr : qrWrong (t q) r) (hn : qrNear r (A q) ε (y q))
    (gap : (Fintype.card κ : ℝ) * (900 * ε) < (A q / 18 - 2*ε) / 8) :
    (∑ i, qrCost (s i) (w i) (x i)) < ∑ i, qrCost (t i) (v i) (y i) := by
  sorry

/-- Lemma 14. Independent proof target. -/
theorem qr_beaten {κ : Type*} [Fintype κ] (x y z : κ → ℝ)
    (h : ∀ i, y i + z i ≤ 2 * x i) (q : κ) (hq : y q + z q < 2 * x q) :
    (∑ i, y i) < (∑ i, x i) ∨ (∑ i, z i) < ∑ i, x i := by
  sorry

/-- Lemma 17. Independent proof target. -/
theorem qr_rescale {p : Fin 7} {A G T η : ℝ} {x : Fin 15 → ℝ}
    (he : η ≤ 1) (ht : 0 < T) (ha : T ≤ A)
    (hg : A * (1-η) ≤ G) (hu : G ≤ T)
    (hx : ∀ i, G * qrUnits p i / 90 ≤ x i ∧ x i ≤ G * qrUnits p i / 90 + (T-G)) :
    qrNear p 1 η (fun i => x i / T) := by
  sorry

/-- Lemma 18. Independent proof target. -/
theorem qr_rate_gap (K : ℕ) {η D A : ℝ}
    (hd : 0 < D) (ha : D ≤ A)
    (h : η * (108 * (7200 * (K:ℝ) + 2)) < 1) :
    (K:ℝ) * (900 * (6*η*D)) < (A/18 - 2*(6*η*D))/8 := by
  sorry

/-- Theorem 19. Independent proof target. -/
theorem qr_eventual_unique {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (X : ι → κ → Fin 15 → ℕ → Ω → ℝ)
    (M : ι → κ → Fin 15 → ℝ)
    (f : (Fin 15 → ℝ) → Fin 15 → ℝ)
    (s : ι → κ → Fin 3) (w : ι → κ → QRPair → ℝ) (truth : ι)
    (p : κ → Fin 7) (A : κ → ℝ) {δ ε : ℝ}
    (he : 0 ≤ ε) (hd : δ < ε) (ha : ∀ q, 0 ≤ A q)
    (hw : ∀ e q, qrWeights (s e q) (w e q))
    (hint : ∀ e q i, Integrable (X e q i 0) μ)
    (hind : ∀ e q i, Pairwise (fun j k => IndepFun (X e q i j) (X e q i k) μ))
    (hid : ∀ e q i j, IdentDistrib (X e q i j) (X e q i 0) μ μ)
    (hmean : ∀ e q i, M e q i = ∫ ω, X e q i 0 ω ∂μ)
    (hf : ∀ e q, ContinuousAt f (M e q))
    (ht : ∀ q, qrTrue (s truth q) (p q))
    (hm : ∀ q, qrNear (p q) (A q) δ (f (M truth q)))
    (witness : ∀ e, e ≠ truth → ∃ q r, qrWrong (s e q) r ∧
      qrNear r (A q) δ (f (M e q)) ∧
      (Fintype.card κ : ℝ) * (900 * ε) < (A q / 18 - 2*ε) / 8) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ e, e ≠ truth →
      (∑ q, qrCost (s truth q) (w truth q) (f (qrMean (X truth q) m ω))) <
        ∑ q, qrCost (s e q) (w e q) (f (qrMean (X e q) m ω)) := by
  sorry

end StrideConsistencyChallenge
