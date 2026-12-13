import GlobalPruning

namespace GlobalPruningChallenge
open GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Lemma 2: pruning fibers are chains. -/
theorem fiber_comparable {S : Finset (Finset α)} (hS : Laminar S)
    {L t a b : Finset α} (ht : t.Nonempty)
    (ha : a ∈ fiber S L t) (hb : b ∈ fiber S L t) : a ⊆ b ∨ b ⊆ a := by
  exact GlobalPruning.fiber_comparable hS ht ha hb

/-- Lemma 2: at most m+1 source edges. -/
theorem fiber_card_le {S : Finset (Finset α)} (hS : Laminar S)
    (L t : Finset α) (ht : t.Nonempty) :
    (fiber S L t).card ≤ missing L + 1 := by
  exact GlobalPruning.fiber_card_le hS L t ht

/-- Lemma 4: sharp orthant operator bound. -/
theorem prune_norm_le {S : Finset (Finset α)} (hS : Laminar S)
    (L : Finset α) (v : Weight α) (hv : ∀ s, s ∉ S → v s = 0) :
    ‖prune L v‖ ≤ Real.sqrt (missing L + 1) * ‖v‖ := by
  exact GlobalPruning.prune_norm_le hS L v hv

/-- Lemma 4: arbitrary segment endpoint differences. -/
theorem prune_segment_le (L : Finset α) {x y : Weight α}
    (hxy : SameOrthant x y) :
    dist (prune L x) (prune L y) ≤ Real.sqrt (missing L + 1) * dist x y := by
  exact GlobalPruning.prune_segment_le L hxy

/-- Theorem 1: every polygonal path. -/
theorem chain_pruned_length_le (L : Finset α) {x y : Weight α} (p : Chain x y) :
    (p.pruned L).length ≤ Real.sqrt (missing L + 1) * p.length := by
  exact GlobalPruning.Chain.pruned_length_le L p

/-- Theorem 1: ambient path infimum. -/
theorem global_pruning_lipschitz (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) :
    bhv (prune L x) (prune L y) ≤ Real.sqrt (missing L + 1) * bhv x y := by
  exact GlobalPruning.global_pruning_lipschitz L hx hy

/-- Lemma 3: literal retained subcomplex isometry. -/
theorem retained_isometry (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hxL : SupportedOn L x) (hyL : SupportedOn L y) :
    retainedBhv L x y = bhv x y := by
  exact GlobalPruning.retained_isometry L hx hy hxL hyL

/-- Theorem 1: intrinsic reduced BHV distance. -/
theorem retained_pruning_lipschitz (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) :
    retainedBhv L (prune L x) (prune L y) ≤
      Real.sqrt (missing L + 1) * bhv x y := by
  exact GlobalPruning.retained_pruning_lipschitz L hx hy

/-- Theorem 1: equality examples for every m. -/
theorem sharp_family (m : ℕ) :
    let L := ladderRetained m
    let x := indicator (ladder m)
    IsTree x ∧ missing L = m ∧
      bhv x 0 = Real.sqrt (m + 1) ∧
      bhv (prune L x) 0 = m + 1 := by
  exact GlobalPruning.sharp_family m

/-- Theorem 1: no smaller universal constant. -/
theorem sharp_factor (m : ℕ) (C : ℝ)
    (hC : ∀ (x y : Weight (Fin (m + 2))), IsTree x → IsTree y →
      bhv (prune (ladderRetained m) x) (prune (ladderRetained m) y) ≤ C * bhv x y) :
    Real.sqrt (m + 1) ≤ C := by
  exact GlobalPruning.sharp_factor m C hC

/-- Proposition 5: exact zero tolerance. -/
theorem relaxed_zero_iff (L : Finset α) (target x : Weight α) :
    Relaxed L target 0 x ↔ IsTree x ∧ prune L x = target := by
  exact GlobalPruning.relaxed_zero_iff L target x

/-- Proposition 5: nesting. -/
theorem relaxed_monotone (L : Finset α) (target x : Weight α) {ε δ : ℝ}
    (h : ε ≤ δ) : Relaxed L target ε x → Relaxed L target δ x := by
  exact GlobalPruning.relaxed_monotone L target x h

/-- Proposition 5: global target perturbation. -/
theorem relaxed_target_stability (L : Finset α) {target target' x : Weight α}
    {ε δ : ℝ} (h : Relaxed L target ε x) (hδ : CoordinateClose target target' δ) :
    Relaxed L target' (ε + δ) x := by
  exact GlobalPruning.relaxed_target_stability L h hδ

/-- Proposition 5: all-radius neighborhood bound. -/
theorem neighborhood_in_relaxation (L : Finset α) {target x y : Weight α}
    {r : ℝ} (hx : IsTree x) (hy : IsTree y) (hyt : prune L y = target)
    (hxy : bhv x y ≤ r) :
    Relaxed L target (Real.sqrt (missing L + 1) * r) x := by
  exact GlobalPruning.neighborhood_in_relaxation L hx hy hyt hxy

/-- Proposition 5: candidate rejection certificate. -/
theorem residual_certificate (L : Finset α) {target x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hyt : prune L y = target)
    (t : Finset α) :
    |prune L x t - target t| / Real.sqrt (missing L + 1) ≤ bhv x y := by
  exact GlobalPruning.residual_certificate L hx hy hyt t

/-- Proposition 5: extension pair distance certificate. -/
theorem fiber_distance_certificate (L : Finset α) {x y t u : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hxt : prune L x = t) (hyu : prune L y = u) :
    bhv t u / Real.sqrt (missing L + 1) ≤ bhv x y := by
  exact GlobalPruning.fiber_distance_certificate L hx hy hxt hyu

/-- Proposition 6: exact all-orthant linear systems. -/
theorem relaxed_iff_finite_lp (L : Finset α) (target x : Weight α) (ε : ℝ) :
    Relaxed L target ε x ↔
      ∃ S : Finset (Finset α), Laminar S ∧ ∅ ∉ S ∧ RowsFeasible L target ε S x := by
  exact GlobalPruning.relaxed_iff_finite_lp L target x ε

/-- Proposition 6: arbitrary finite common-anchor profiles. -/
theorem simultaneous_relaxation_iff_lp {ι : Type*} [Fintype ι]
    (L : ι → Finset α) (target : ι → Weight α) (x : Weight α) (ε : ℝ) :
    (IsTree x ∧ ∀ i t, |prune (L i) x t - target i t| ≤ ε) ↔
      ∃ S : Finset (Finset α), Laminar S ∧ ∅ ∉ S ∧
        (∀ s, 0 ≤ x s) ∧ (∀ s, s ∉ S → x s = 0) ∧
        ∀ i t, let r :=
          (if t.Nonempty then ∑ s ∈ fiber S (L i) t, x s else 0) - target i t;
          -ε ≤ r ∧ r ≤ ε := by
  exact GlobalPruning.simultaneous_relaxation_iff_lp L target x ε

/-- Section 5: explicit logarithmic-factor obstruction. -/
theorem sixty_four_taxon_witness :
    IsTree (indicator (ladder 61)) ∧
      bhv (prune (ladderRetained 61) (indicator (ladder 61))) 0 >
        6 * bhv (indicator (ladder 61)) 0 := by
  exact GlobalPruning.sixty_four_taxon_witness

/-- Proposition 7: exact positive binary four-taxon distance. -/
theorem local_distance : bhv localBase localPerturbed = Real.sqrt 2 / 6 := by
  exact GlobalPruning.local_distance

/-- Proposition 7: all projected coordinate residuals. -/
theorem local_residual_formula (t : Finset (Fin 3)) :
    prune (ladderRetained 1) localPerturbed t -
      prune (ladderRetained 1) localBase t =
      if t = {0} then (1 / 3 : ℝ) else 0 := by
  exact GlobalPruning.local_residual_formula t

/-- Proposition 7: attained residual 1/3. -/
theorem local_projected_residual :
    |prune (ladderRetained 1) localPerturbed {0} -
      prune (ladderRetained 1) localBase {0}| = (1 / 3 : ℝ) := by
  exact GlobalPruning.local_projected_residual

/-- Proposition 7: target lengths 2,1,1. -/
theorem local_target_formula (t : Finset (Fin 3)) :
    prune (ladderRetained 1) localBase t =
      if t = {0} then 2 else
      if t = {2} ∨ t = ladderRetained 1 then 1 else 0 := by
  exact GlobalPruning.local_target_formula t

/-- Proposition 7: small-radius inclusion counterexample. -/
theorem local_neighborhood_obstruction :
    IsTree localBase ∧ IsTree localPerturbed ∧ SameOrthant localBase localPerturbed ∧
      bhv localBase localPerturbed < (1 / 4 : ℝ) ∧
      ¬ Relaxed (ladderRetained 1) (prune (ladderRetained 1) localBase)
          (1 / 4 : ℝ) localPerturbed ∧
      (∀ t, prune (ladderRetained 1) localBase t ≠ 0 →
        2 * (1 / 4 : ℝ) < prune (ladderRetained 1) localBase t) := by
  exact GlobalPruning.local_neighborhood_obstruction

end GlobalPruningChallenge
