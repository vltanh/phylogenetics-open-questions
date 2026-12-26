module
public import DiscoCount.Defs

@[expose] public noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace DiscoCount
variable {Ω V L : Type*} [MeasurableSpace Ω]

private theorem tip_identity (P : CountProcess Ω V L) (h : BranchingLaws P) (i : L) (ω : Ω) :
    (P.count (P.tree.tip i) ω : ℝ) = P.tipScale i * scaled P (P.tree.tip i) ω := by
  unfold scaled
  rw [h.balancedTips]
  have hi := h.positiveTipScale i
  have hw := h.positiveCommon ω
  field_simp

theorem observed_first (P : CountProcess Ω V L) (h : BranchingLaws P) (i : L) :
    (∫ ω, observedReal P i ω ∂P.law) =
      (P.observationScale i * P.tipScale i) * ∫ ω, scaled P P.tree.root ω ∂P.law := by
  let _ := h.probability
  rw [← integral_condExp h.observationInformation_le, integral_congr_ae (h.observedSingle i)]
  simp_rw [tip_identity P h i, ← mul_assoc]
  rw [integral_const_mul, ← integral_condExp (h.information_le P.tree.root),
    integral_congr_ae (h.rootMean _)]

theorem observed_cross (P : CountProcess Ω V L) (h : BranchingLaws P) (i j : L) (hne : i ≠ j) :
    (∫ ω, observedReal P i ω * observedReal P j ω ∂P.law) =
      (P.observationScale i * P.tipScale i) * (P.observationScale j * P.tipScale j) *
        ∫ ω, (scaled P (P.tree.lca i j) ω)^2 ∂P.law := by
  let _ := h.probability
  rw [← integral_condExp h.observationInformation_le, integral_congr_ae (h.observedPair i j hne)]
  rw [← integral_congr_ae (h.splitProduct i j hne),
    integral_condExp (h.information_le _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [tip_identity P h i, tip_identity P h j]
  ring

private theorem off_observation (P : CountProcess Ω V L) (i : L)
    (ω : Ω) (h : ω ∉ nonemptyObservation P) : observedReal P i ω = 0 := by
  have hz : ¬ 0 < P.observed i ω := fun hp => h ⟨i,hp⟩
  simp [observedReal, Nat.eq_zero_of_not_pos hz]

theorem survival_positive [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P) :
    0 < survival P := by
  let _ := h.probability
  obtain ⟨i⟩ := ‹Nonempty L›
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro he
  have hp := mul_pos (mul_pos (h.positiveObservationScale i) (h.positiveTipScale i)) h.positiveMean
  rw [← observed_first P h i, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (off_observation P i), setIntegral_measure_zero _ he] at hp
  exact lt_irrefl _ hp

theorem copy_count_similarity [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P) :
    0 < survival P ∧ ∀ i j, i ≠ j → similarity P i j = nodeSimilarity P (P.tree.lca i j) := by
  have hp := survival_positive P h
  refine ⟨hp, ?_⟩
  intro i j hne
  unfold similarity observedMean nodeSimilarity
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (off_observation P i),
    setIntegral_eq_integral_of_forall_compl_eq_zero (off_observation P j),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hω => by
      rw [off_observation P i ω hω, zero_mul]), observed_cross P h i j hne,
      observed_first P h i, observed_first P h j]
  have hi := h.positiveTipScale i
  have hj := h.positiveTipScale j
  have hri := h.positiveObservationScale i
  have hrj := h.positiveObservationScale j
  have hm := h.positiveMean
  field_simp

theorem second_moment_step (P : CountProcess Ω V L) (h : BranchingLaws P)
    (v w : V) (edge : P.tree.edge v w) :
    (∫ ω, (scaled P w ω - scaled P v ω)^2 ∂P.law) =
      (∫ ω, scaled P w ω ^ 2 ∂P.law) - ∫ ω, scaled P v ω ^ 2 ∂P.law := by
  let _ := h.probability
  have h2 : ∀ u, MemLp (scaled P u) 2 P.law := fun u =>
    (memLp_two_iff_integrable_sq (h.integrableScaled u).aestronglyMeasurable).mpr
      (h.squaredScaled u)
  have hi := (h2 v).integrable_mul (h2 w)
  have cross : (∫ ω, (scaled P v * scaled P w) ω ∂P.law) =
      ∫ ω, scaled P v ω ^ 2 ∂P.law := by
    rw [← integral_condExp (h.information_le v)]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (h.measurableScaled v) hi (h.integrableScaled w), h.conditionalMean v w edge] with ω a b
    rw [a, Pi.mul_apply, b, sq]
  have he : (fun ω => (scaled P w ω - scaled P v ω)^2) = fun ω =>
      scaled P w ω ^ 2 - 2 * (scaled P v * scaled P w) ω + scaled P v ω ^ 2 := by
    ext ω
    rw [Pi.mul_apply]
    ring
  have hh : Integrable (fun ω => scaled P w ω ^ 2 - 2 * (scaled P v * scaled P w) ω)
      P.law := (h.squaredScaled w).sub (hi.const_mul 2)
  rw [he, integral_add hh (h.squaredScaled v),
      integral_sub (h.squaredScaled w) (hi.const_mul 2), integral_const_mul, cross]
  ring

theorem positive_internal_increment [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P)
    (v w : V) (edge : P.tree.internalEdge v w) :
    nodeSimilarity P v < nodeSimilarity P w := by
  have hp := h.positiveEdgeVariance v w edge
  rw [second_moment_step P h v w (h.internalIsEdge v w edge)] at hp
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_pos.mp hp)
    (survival_positive P h)) (sq_pos_of_pos h.positiveMean)

end DiscoCount
