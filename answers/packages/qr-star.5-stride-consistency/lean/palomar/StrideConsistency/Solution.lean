module
public import StrideConsistency.Main

@[expose] public section
open Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

namespace StrideConsistencyChallenge
open StrideConsistency
variable {α : Type*} [DecidableEq α]

/-- Lemma 1. Exact interface, proved by the corresponding library theorem. -/
theorem noLoss_detected_clade {s g : StrideConsistency.Tree α} (valid : s.Valid)
    (history : NoLoss s g) {B : Finset α}
    (call : Detected s.blocks s.taxa ∅ g B) : B ∈ s.clades := by
  exact StrideConsistency.noLoss_detected_clade valid history call

/-- Lemma 1, list form. Exact interface, proved by the corresponding library theorem. -/
theorem noLoss_sound_calls {s g : StrideConsistency.Tree α} (valid : s.Valid) (history : NoLoss s g)
    (calls : List (Finset α))
    (actual : ∀ C ∈ calls, Detected s.blocks s.taxa ∅ g C) : SoundCalls s calls := by
  exact StrideConsistency.noLoss_sound_calls valid history calls actual

/-- Lemma 2. Exact interface, proved by the corresponding library theorem. -/
theorem isolated_duplication_strong {a b : StrideConsistency.Tree α}
    (valid : (StrideConsistency.Tree.fork a b).Valid) (ha : 1 < a.taxa.card) :
    StrongPairCall (StrideConsistency.Tree.fork a b).blocks (StrideConsistency.Tree.fork a b).taxa a a a := by
  exact StrideConsistency.isolated_duplication_strong valid ha

/-- Theorem 3. Exact interface, proved by the corresponding library theorem. -/
theorem root_certificate_edges_iff {a b : StrideConsistency.Tree α} (valid : (StrideConsistency.Tree.fork a b).Valid)
    {calls : List (Finset α)} (sound : SoundCalls (.fork a b) calls) :
    RootWitnesses a.taxa b.taxa calls ↔
      ∀ R ∈ (StrideConsistency.Tree.fork a b).blocks, RootSplit (StrideConsistency.Tree.fork a b).taxa R →
        (score (StrideConsistency.Tree.fork a b).taxa R calls = 0 ↔ R = a.taxa ∨ R = b.taxa) := by
  exact StrideConsistency.root_certificate_edges_iff valid sound

/-- Lemma 4. Exact interface, proved by the corresponding library theorem. -/
theorem robust_batch {U A R : Finset α} {good bad : List (Finset α)} {W E : ℕ}
    (true_good : score U A good = 0) (wrong_good : W ≤ score U R good)
    (true_bad : score U A bad ≤ E) (gap : E < W) :
    score U A (good ++ bad) < score U R (good ++ bad) := by
  exact StrideConsistency.robust_batch true_good wrong_good true_bad gap

/-- Lemma 5(a). Exact interface, proved by the corresponding library theorem. -/
theorem detector_count_bound {s g : StrideConsistency.Tree α} (valid : s.Valid)
    (accepted : Finset (Fin g.innerNodes × Fin 3 × {B // B ∈ s.blocks})) :
    accepted.card ≤ 12*s.taxa.card*g.tips := by
  exact StrideConsistency.detector_count_bound valid accepted

/-- Lemma 5(b). Exact interface, proved by the corresponding library theorem. -/
theorem length_le_time_mul_tips (g : TimedTree) (nonnegative : g.Nonnegative)
    {H : ℝ} (time : g.height ≤ H) : g.length ≤ H*g.tips := by
  exact StrideConsistency.TimedTree.length_le_time_mul_tips g nonnegative time

/-- Lemma 6. Exact interface, proved by the corresponding library theorem. -/
theorem total_count_second_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (N : ι → Ω → ℝ) {q : ℝ}
    (square : ∀ i, MemLp (N i) 2 μ)
    (moments : ∀ i, (∫ ω, (N i ω)^2 ∂μ) ≤ q) :
    (∫ ω, (∑ i, N i ω)^2 ∂μ) ≤ (Fintype.card ι : ℝ)^2*q := by
  exact StrideConsistency.total_count_second_moment μ N square moments

/-- Lemma 7(a). Exact interface, proved by the corresponding library theorem. -/
theorem poisson_weighted_error {C ρ H N B : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hN : 0 ≤ N) (length : B ≤ H*N) :
    C*N*(1-Real.exp (-ρ*B)) ≤ C*ρ*H*N^2 := by
  exact StrideConsistency.poisson_weighted_error hC hρ hN length

/-- Lemma 7(b). Exact interface, proved by the corresponding library theorem. -/
theorem integrated_loss_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N B : Ω → ℝ} {C ρ H Q : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hH : 0 ≤ H)
    (hN : ∀ ω, 0 ≤ N ω) (length : ∀ ω, B ω ≤ H*N ω)
    (intN : Integrable (fun ω => (N ω)^2) μ)
    (intE : Integrable (fun ω => C*N ω*(1-Real.exp (-ρ*B ω))) μ)
    (moment : (∫ ω, (N ω)^2 ∂μ) ≤ Q) :
    (∫ ω, C*N ω*(1-Real.exp (-ρ*B ω)) ∂μ) ≤ C*ρ*H*Q := by
  exact StrideConsistency.integrated_loss_budget μ hC hρ hH hN length intN intE moment

/-- Lemma 8(a). Exact interface, proved by the corresponding library theorem. -/
theorem pointwise_score_gap {α : Type*} [DecidableEq α] {a b : StrideConsistency.Tree α}
    (valid : (StrideConsistency.Tree.fork a b).Valid) (calls : List (Finset α))
    (R : Finset α) (loss witness : Prop) {E : ℝ}
    (loss_free : ¬loss → SoundCalls (.fork a b) calls)
    (witness_good : witness → ¬loss)
    (witness_call : witness → ∃ C ∈ calls, Straddles (StrideConsistency.Tree.fork a b).taxa R C)
    (budget : (score (StrideConsistency.Tree.fork a b).taxa a.taxa calls:ℝ) ≤ E) :
    (if witness then (1:ℝ) else 0) - (if loss then E else 0) ≤
      (score (StrideConsistency.Tree.fork a b).taxa R calls:ℝ) - score (StrideConsistency.Tree.fork a b).taxa a.taxa calls := by
  exact StrideConsistency.pointwise_score_gap valid calls R loss witness loss_free witness_good witness_call budget

/-- Lemma 8(b). Exact interface, proved by the corresponding library theorem. -/
theorem positive_loss_expected_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D W E : Ω → ℝ} {n b Λ ρ H L : ℝ}
    (intD : Integrable D μ) (intW : Integrable W μ) (intE : Integrable E μ)
    (pointwise : ∀ ω, W ω-E ω ≤ D ω)
    (witness : witnessBound b Λ ρ L ≤ ∫ ω, W ω ∂μ)
    (errors : (∫ ω, E ω ∂μ) ≤ lossBudget n Λ ρ H) :
    margin n b Λ ρ H L ≤ ∫ ω, D ω ∂μ := by
  exact StrideConsistency.positive_loss_expected_gap μ intD intW intE pointwise witness errors

/-- Theorem 9(a). Exact interface, proved by the corresponding library theorem. -/
theorem loss_radius_pos {n b Λ H L : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hΛ : 0 < Λ) (hH : 0 < H) : 0 < lossRadius n b Λ H L := by
  exact StrideConsistency.loss_radius_pos hn hb hΛ hH

/-- Theorem 9(b). Exact interface, proved by the corresponding library theorem. -/
theorem explicit_margin_lower_bound {n b Λ ρ H L : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hΛ : 0 < Λ) (hH : 0 < H)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (small : ρ ≤ lossRadius n b Λ H L) :
    b * Real.exp (-4*Λ*L) / 2 ≤ margin n b Λ ρ H L := by
  exact StrideConsistency.explicit_margin_lower_bound hn hb hΛ hH hL hρ small

/-- Theorem 10. Exact interface, proved by the corresponding library theorem. -/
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
  exact StrideConsistency.all_roots_error_bound μ X hδ square independent means variances m hm

/-- Theorem 11. Exact interface, proved by the corresponding library theorem. -/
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
  exact StrideConsistency.iid_scores_eventually_unique μ U A roots calls integrable independent identical positive

end StrideConsistencyChallenge
