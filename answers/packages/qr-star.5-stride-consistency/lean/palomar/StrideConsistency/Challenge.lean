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
    Singleton calls are allowed too; they never change a rooting score. -/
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

/-- The nonterminal local test: common minimum block, expected grandchild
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

end StrideConsistencyChallenge
