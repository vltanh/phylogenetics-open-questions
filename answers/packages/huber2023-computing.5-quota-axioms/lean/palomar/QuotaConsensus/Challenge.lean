module

public import QuotaConsensus.Intersections
public import QuotaConsensus.QuotaDefs
public import QuotaConsensus.CostDefs

@[expose] public section

namespace QuotaConsensusChallenge
open QuotaConsensus Finset

theorem universal_iff {p q : ℚ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Universal p q ↔ (1 / 2 ≤ p ∧ 2 / 3 ≤ q ∧ p ≤ q) := by
  sorry

theorem consensus_compatible {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {P : ι → System α} {w : ι → ℚ} (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hpq : p ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (consensus P w p q) := by
  sorry

theorem canonical_repairs {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {P : ι → System α} {w : ι → ℚ} (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    let F := consensus P w p q
    Compatible (complete F) ∧ Compatible (prune F) ∧
    F ⊆ complete F ∧ prune F ⊆ F ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F) := by
  sorry

theorem published_lemma_counterexample :
    ¬Compatible (consensus distinctProfile quarters (3 / 4) (2 / 3)) := by
  sorry

theorem distinctProfile_ok : ∀ i, Compatible (distinctProfile i) := by
  sorry

theorem distinctProfile_injective : Function.Injective distinctProfile := by
  sorry

theorem quarters_ok : Weights quarters := by
  sorry

theorem representation {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ↔ ∃! W : Families ι, Admissible W ∧ Represents R W := by
  sorry

theorem sufficient {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {W : Families ι} {R : Rule α ι} (rep : Represents R W) (hW : Admissible W) : Principles R := by
  sorry

theorem necessary {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {W : Families ι} {R : Rule α ι} (size : 3 ≤ Fintype.card α) (h : Principles R) (rep : Represents R W) :
    Admissible W := by
  sorry

theorem unique_family {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {W : Families ι} {R : Rule α ι} (size : 3 ≤ Fintype.card α) {U : Families ι}
    (rep : Represents R W) (other : Represents R U) : W = U := by
  sorry

theorem singleton_rule {α ι : Type*} [Fintype α] [DecidableEq α] (size : Fintype.card α = 1) (R : Rule α ι)
    (safe : ∀ P, Ballots P → Compatible (R P)) [Nonempty ι] : Strict R := by
  sorry

theorem pair_representation {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (size : Fintype.card α = 2) (R : Rule α ι) :
    Principles R ↔ ∃! U : Finset ι → Prop, U univ ∧
      (∀ A B, U A → U B → ∃ i, i ∈ A ∧ i ∈ B) ∧ Represents R (fun _ => U) := by
  sorry

theorem stable_extension {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {β : Type*} [Fintype β] [DecidableEq β] (e : α ↪ β) (W : Families ι) (hw : Admissible W)
    (P : Profile α ι) (hp : Ballots P) :
    elect W (fun i => extendBallot e (P i)) = extendBallot e (elect W P) := by
  sorry

theorem anonymity_iff {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {W : Families ι} {R : Rule α ι} (size : 3 ≤ Fintype.card α) (rep : Represents R W) :
    Anonymous R ↔ SymmetricVotes W := by
  sorry

theorem responsiveness_iff {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {W : Families ι} {R : Rule α ι} (size : 3 ≤ Fintype.card α) (rep : Represents R W) :
    Responsive R ↔ Upward W := by
  sorry

theorem anonymous_bounds {ι : Type*} [Fintype ι] {W : Families ι} (sym : SymmetricVotes W) :
    Admissible W ↔ W true univ ∧
      (∀ A B, W true A → A ⊆ B → W false B) ∧
      (∀ A, W false A → Fintype.card ι < 2 * A.card) ∧
      (∀ A, W true A → 2 * Fintype.card ι < 3 * A.card) := by
  sorry

theorem threshold_characterization {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ∧ Anonymous R ∧ Responsive R ↔
      ∃ s t : ℕ, Feasible (Fintype.card ι) s t ∧ Represents R (thresholds ι s t) := by
  sorry

theorem majority_principles {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι] :
    Principles (elect (majority ι) : Rule α ι) ∧ Anonymous (elect (majority ι) : Rule α ι) ∧
      Responsive (elect (majority ι) : Rule α ι) := by
  sorry

theorem majority_consensus {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι] (P : Profile α ι) (hp : Ballots P) :
    elect (majority ι) P =
      consensus P (fun _ => 1 / (Fintype.card ι : ℚ)) (1 / 2) (2 / 3) := by
  sorry

theorem majority_greatest {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {R : Rule α ι} (size : 3 ≤ Fintype.card α)
    (h : Principles R) (anon : Anonymous R) (P : Profile α ι) (hp : Ballots P) :
    R P ⊆ elect (majority ι) P := by
  sorry

theorem veto_characterization {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ∧ Commuting R ↔
      ∃ S T : Finset ι, S.Nonempty ∧ S ⊆ T ∧ Represents R (veto S T) := by
  sorry

theorem strict_characterization {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι] (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ∧ Anonymous R ∧ Commuting R ↔ Strict R := by
  sorry

theorem pooling_characterization {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : Rule α ι) :
    Faithful R ∧ Pooling R ↔ Strict R := by
  sorry

theorem distinct_test {ι : Type*} [Fintype ι] [Nonempty ι] (W : Families ι) (full : ∀ b, W b univ)
    (empty : ∀ b, ¬W b ∅) : DistinctTest W ↔ Admissible W := by
  sorry

theorem fixed_size {ι : Type*} [Fintype ι] {p q : ℝ} [Nonempty ι] (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    DistinctTest (Unweighted p q ι) ↔
      Feasible (Fintype.card ι) (⌊p * Fintype.card ι⌋₊ + 1)
        (⌊q * Fintype.card ι⌋₊ + 1) := by
  sorry

theorem weighted_admissible {ι : Type*} [Fintype ι] {p q : ℝ} {w : ι → ℝ} (hw : Normalized w)
    (hp : 1/2 ≤ p) (hq : 2/3 ≤ q) (hpq : p ≤ q) (hq1 : q < 1) :
    Admissible (Weighted p q w) := by
  sorry

theorem exact_real_quotas {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    (RealUniversal p q ↔ DistinctUniversal p q) ∧
    (DistinctUniversal p q ↔ 1/2 ≤ p ∧ 2/3 ≤ q ∧ p ≤ q) := by
  sorry

theorem repair_domain {α : Type*} [Fintype α] [DecidableEq α] (F : System α) :
    (Compatible (complete F) ∧ Compatible (prune F)) ↔
    (univ, ∅) ∈ F ∧ (∀ x : α, ({x}, ∅) ∈ F) ∧ ∃ G, Compatible G ∧ F ⊆ G := by
  sorry

theorem real_repairs {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] {p q : ℝ} (P : Profile α ι) (w : ι → ℝ) (hp : Ballots P)
    (hw : Normalized w) (low : 1/2 ≤ p) (high : 2/3 ≤ q) (top : p < 1) :
    let F := elect (Weighted p q w) P
    Compatible (complete F) ∧ Compatible (prune F) ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F) := by
  sorry

theorem mixed_valid {α : Type*} [Fintype α] [DecidableEq α] {F : System α} {T : System α} (hc : Compatible (complete F)) (hp : Compatible (prune F))
    (sub : T ⊆ missing F) : Compatible (mixed F T) := by
  sorry

theorem mixed_cost {α : Type*} [DecidableEq α] {F : System α} {T : System α} (sub : T ⊆ missing F) (add drop : SP α → ℝ) :
    cost F (mixed F T) add drop =
      ∑ d ∈ missing F, if d ∈ T then add d else dropCost F drop d := by
  sorry

theorem best_mixed {α : Type*} [Fintype α] [DecidableEq α] {F : System α} {add drop : SP α → ℝ} (hc : Compatible (complete F)) (hp : Compatible (prune F))
    (ha : ∀ a, 0 ≤ add a) (hd : ∀ a, 0 ≤ drop a) :
    Compatible (mixed F (choices F add drop)) ∧
    cost F (mixed F (choices F add drop)) add drop = price F add drop ∧
    ∀ G, Compatible G → price F add drop ≤ cost F G add drop := by
  sorry

theorem optimal_iff {α : Type*} [Fintype α] [DecidableEq α] {F : System α} {add drop : SP α → ℝ} (hc : Compatible (complete F)) (hp : Compatible (prune F))
    (ha : ∀ a, 0 < add a) (hd : ∀ a, 0 < drop a) (G : System α) :
    (Compatible G ∧ ∀ K, Compatible K → cost F G add drop ≤ cost F K add drop) ↔
      ∃ T, cheapest F T add drop ∧ G = mixed F T := by
  sorry

end QuotaConsensusChallenge
