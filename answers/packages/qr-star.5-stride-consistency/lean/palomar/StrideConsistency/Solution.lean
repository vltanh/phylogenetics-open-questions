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

/-- Lemma 12. Exact interface, proved by the corresponding library theorem. -/
theorem qr_table_true (s : Fin 3) (p : Fin 7) (ht : qrTrue s p) :
    ∀ z ∈ qrPairs s, qrUnits p z.2 ≤ qrUnits p z.1 := by
  exact StrideConsistency.qr_table_true s p ht

/-- Lemma 12. Exact interface, proved by the corresponding library theorem. -/
theorem qr_table_wrong (s : Fin 3) (p : Fin 7) (hw : qrWrong s p) :
    ∃ z ∈ qrPairs s, qrUnits p z.1 + 5 ≤ qrUnits p z.2 := by
  exact StrideConsistency.qr_table_wrong s p hw

/-- Lemma 12. Exact interface, proved by the corresponding library theorem. -/
theorem qr_table_size (s : Fin 3) : (qrPairs s).length ≤ 225 := by
  exact StrideConsistency.qr_table_size s

/-- Lemma 12. Exact interface, proved by the corresponding library theorem. -/
theorem qr_profile_total (p : Fin 7) : (∑ i : Fin 15, qrUnits p i) = 90 := by
  exact StrideConsistency.qr_profile_total p

/-- Lemma 13. Exact interface, proved by the corresponding library theorem. -/
theorem qr_forced_cherry (s : Fin 3) (i j : Fin 15)
    (hcase : (i = 3 ∧ j = 12) ∨ (s = 1 ∧ i = 1 ∧ j = 2))
    (w : QRPair → ℝ) (x : Fin 15 → ℝ) (hx : ∀ t, 0 ≤ x t)
    (hs : ∀ t, t ≠ 0 → t ≠ i → t ≠ j → x t = 0) :
    qrCost s w x =
      w (i,j) * max 0 (x j - x i) + w (j,i) * max 0 (x i - x j) +
      w (0,i) * max 0 (x i - x 0) + w (0,j) * max 0 (x j - x 0) := by
  exact StrideConsistency.qr_forced_cherry s i j hcase w x hx hs

/-- Lemma 14. Exact interface, proved by the corresponding library theorem. -/
theorem qr_caterpillar_rival (w : QRPair → ℝ) (x : Fin 15 → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hs : ∀ t, t ≠ 0 → t ≠ 1 → t ≠ 2 → x t = 0) :
    qrCost 0 w x = w (0,1) * max 0 (x 1 - x 0) +
      w (2,1) * max 0 (x 1 - x 2) := by
  exact StrideConsistency.qr_caterpillar_rival w x hx hs

/-- Lemma 14. Exact interface, proved by the corresponding library theorem. -/
theorem qr_strict_failure (x y z a b : ℝ) (ha : 0 < a) (hb : 1/2 ≤ b) (h : y < z) :
    max 0 (y-x) < a * max 0 (z-y) + a * max 0 (y-z) +
      b * max 0 (y-x) + b * max 0 (z-x) := by
  exact StrideConsistency.qr_strict_failure x y z a b ha hb h

/-- Lemma 14. Exact interface, proved by the corresponding library theorem. -/
theorem qr_rival_sum (x y z b : ℝ) (hb : 1/2 ≤ b) (h : y ≠ z) :
    (max 0 (y-x) + max 0 (y-z)) + (max 0 (z-x) + max 0 (z-y)) <
      2 * (max 0 (z-y) + max 0 (y-z) + b * max 0 (y-x) + b * max 0 (z-x)) := by
  exact StrideConsistency.qr_rival_sum x y z b hb h

/-- Lemma 15. Exact interface, proved by the corresponding library theorem. -/
theorem qr_upper {s : Fin 3} {p : Fin 7} {w : QRPair → ℝ} {x : Fin 15 → ℝ}
    {A ε : ℝ} (ha : 0 ≤ A) (he : 0 ≤ ε) (ht : qrTrue s p) (hw : qrWeights s w)
    (hm : qrNear p A ε x) : qrCost s w x ≤ 900 * ε := by
  exact StrideConsistency.qr_upper ha he ht hw hm

/-- Lemma 15. Exact interface, proved by the corresponding library theorem. -/
theorem qr_nonnegative {s : Fin 3} {w : QRPair → ℝ} (hw : qrWeights s w)
    (x : Fin 15 → ℝ) : 0 ≤ qrCost s w x := by
  exact StrideConsistency.qr_nonnegative hw x

/-- Lemma 15. Exact interface, proved by the corresponding library theorem. -/
theorem qr_lower {s : Fin 3} {p : Fin 7} {w : QRPair → ℝ} {x : Fin 15 → ℝ}
    {A ε : ℝ} (ha : 0 ≤ A) (ht : qrWrong s p) (hw : qrWeights s w)
    (hm : qrNear p A ε x) : (A/18 - 2*ε)/8 ≤ qrCost s w x := by
  exact StrideConsistency.qr_lower ha ht hw hm

/-- Lemma 16. Exact interface, proved by the corresponding library theorem. -/
theorem qr_rising (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    HasSum (fun j : ℕ => a * (1-a)^j * (j+1).ascFactorial k)
      ((k.factorial : ℝ)/a^k) := by
  exact StrideConsistency.qr_rising k ha hb

/-- Lemma 16. Exact interface, proved by the corresponding library theorem. -/
theorem qr_falling (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    HasSum (fun j : ℕ => a * (1-a)^j * j.descFactorial k)
      ((k.factorial : ℝ)*(1-a)^k/a^k) := by
  exact StrideConsistency.qr_falling k ha hb

/-- Lemma 16. Exact interface, proved by the corresponding library theorem. -/
theorem qr_raw_upper (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    (∑' j : ℕ, a * (1-a)^j * ((j:ℝ)+1)^k) ≤ (k.factorial : ℝ)/a^k := by
  exact StrideConsistency.qr_raw_upper k ha hb

/-- Lemma 16. Exact interface, proved by the corresponding library theorem. -/
theorem qr_clean_lower (k m : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    ((k.factorial : ℝ)/a^k) * (1 - (k + (k+1:ℝ)*m)*a) ≤
      ∑' j : ℕ, a * (1-a)^j * (j+1).descFactorial k *
        (1-a^2)^(m*(j+1)-k) := by
  exact StrideConsistency.qr_clean_lower k m ha hb

/-- Lemma 17. Exact interface, proved by the corresponding library theorem. -/
theorem qr_envelope {p : Fin 7} {A G ε : ℝ} {x : Fin 15 → ℝ}
    (hg : A - ε ≤ G) (ha : G ≤ A)
    (hx : ∀ i, G * qrUnits p i / 90 ≤ x i ∧ x i ≤ G * qrUnits p i / 90 + (A-G)) :
    qrNear p A ε x := by
  exact StrideConsistency.qr_envelope hg ha hx

/-- Lemma 17. Exact interface, proved by the corresponding library theorem. -/
theorem qr_product {A B G H u v : ℝ}
    (ha : 0 ≤ A) (hu : 0 ≤ u)
    (hg : A * (1-u) ≤ G) (hh : B * (1-v) ≤ H) (hh' : 0 ≤ H) (hhb : H ≤ B) :
    A * B * (1-u-v) ≤ G * H := by
  exact StrideConsistency.qr_product ha hu hg hh hh' hhb

/-- Lemma 17. Exact interface, proved by the corresponding library theorem. -/
theorem qr_normalized {x : Fin 15 → ℝ} (h : ∑ i, x i ≠ 0) :
    ContinuousAt (fun y : Fin 15 → ℝ => fun i => y i / ∑ j, y j) x := by
  exact StrideConsistency.qr_normalized h

/-- Lemma 18. Exact interface, proved by the corresponding library theorem. -/
theorem qr_separation {κ : Type*} [Fintype κ] (s t : κ → Fin 3)
    (w v : κ → QRPair → ℝ) (x y : κ → Fin 15 → ℝ)
    (p : κ → Fin 7) (A : κ → ℝ) {ε : ℝ}
    (he : 0 ≤ ε) (ha : ∀ q, 0 ≤ A q)
    (hw : ∀ q, qrWeights (s q) (w q)) (hv : ∀ q, qrWeights (t q) (v q))
    (ht : ∀ q, qrTrue (s q) (p q)) (hm : ∀ q, qrNear (p q) (A q) ε (x q))
    (q : κ) (r : Fin 7) (hr : qrWrong (t q) r) (hn : qrNear r (A q) ε (y q))
    (gap : (Fintype.card κ : ℝ) * (900 * ε) < (A q / 18 - 2*ε) / 8) :
    (∑ i, qrCost (s i) (w i) (x i)) < ∑ i, qrCost (t i) (v i) (y i) := by
  exact StrideConsistency.qr_separation s t w v x y p A he ha hw hv ht hm q r hr hn gap

/-- Lemma 14. Exact interface, proved by the corresponding library theorem. -/
theorem qr_beaten {κ : Type*} [Fintype κ] (x y z : κ → ℝ)
    (h : ∀ i, y i + z i ≤ 2 * x i) (q : κ) (hq : y q + z q < 2 * x q) :
    (∑ i, y i) < (∑ i, x i) ∨ (∑ i, z i) < ∑ i, x i := by
  exact StrideConsistency.qr_beaten x y z h q hq

/-- Lemma 17. Exact interface, proved by the corresponding library theorem. -/
theorem qr_rescale {p : Fin 7} {A G T η : ℝ} {x : Fin 15 → ℝ}
    (he : η ≤ 1) (ht : 0 < T) (ha : T ≤ A)
    (hg : A * (1-η) ≤ G) (hu : G ≤ T)
    (hx : ∀ i, G * qrUnits p i / 90 ≤ x i ∧ x i ≤ G * qrUnits p i / 90 + (T-G)) :
    qrNear p 1 η (fun i => x i / T) := by
  exact StrideConsistency.qr_rescale he ht ha hg hu hx

/-- Lemma 18. Exact interface, proved by the corresponding library theorem. -/
theorem qr_rate_gap (K : ℕ) {η D A : ℝ}
    (hd : 0 < D) (ha : D ≤ A)
    (h : η * (108 * (7200 * (K:ℝ) + 2)) < 1) :
    (K:ℝ) * (900 * (6*η*D)) < (A/18 - 2*(6*η*D))/8 := by
  exact StrideConsistency.qr_rate_gap K hd ha h

/-- Theorem 19. Exact interface, proved by the corresponding library theorem. -/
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
  exact StrideConsistency.qr_eventual_unique μ X M f s w truth p A he hd ha hw hint hind hid hmean hf ht hm witness

end StrideConsistencyChallenge
