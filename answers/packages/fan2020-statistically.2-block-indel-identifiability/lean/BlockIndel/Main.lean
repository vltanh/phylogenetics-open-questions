import BlockIndel.BackwardUniqueness

namespace BlockIndel

open Set Filter
open scoped Topology

variable {S : Type*} [DecidableEq S] {G : EventGenerator S}

theorem finite_signed_injective_bounded (P : Transition G) {C : ℝ} {B M : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v)
    {T : ℝ} (hT : 0 ≤ T) (hzero : ∀ y, evolve P v T y = 0) :
    ∀ y, coefficient v y = 0 := by
  intro y
  rw [← evolve_initial P v y]
  apply backward_uniqueness
    (fun n => evolve_contDiffOn P v y n) (evolve_continuous_zero P v y)
    (variation_nonneg v) (derivativeScale_pos hG.1 M B)
    (fun k t ht => evolve_derivative_bound P hG v hv y k ht)
  intro t _ ht
  exact evolve_zero_future P v hT hzero ht y

theorem packet_has_bound (height : S → ℕ) (v : Packet S) :
    ∃ M, BoundedBy height M v := by
  induction v with
  | nil => exact ⟨0, by simp [BoundedBy]⟩
  | cons x v ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (height x.1) M, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_max_left _ _
    · exact (hM z hz).trans (le_max_right _ _)

/-- Every finite signed initial measure is determined by its finite-time law. -/
theorem finite_signed_injective (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (v : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ y, evolve P v T y = 0) : ∀ y, coefficient v y = 0 := by
  obtain ⟨M, hM⟩ := packet_has_bound G.height v
  exact finite_signed_injective_bounded P hG v hM hT hzero

/-- Two finite signed laws agree coefficient by coefficient when their evolved laws agree. -/
theorem finite_initial_laws_identifiable (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) (v w : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (heq : ∀ y, evolve P v T y = evolve P w T y) :
    ∀ y, coefficient v y = coefficient w y := by
  have hzero : ∀ y, evolve P (v ++ scale (-1) w) T y = 0 := by
    intro y
    simp only [evolve, evaluate_append, evaluate_scale]
    have hy := heq y
    unfold evolve at hy
    linarith
  have hc := finite_signed_injective P hG (v ++ scale (-1) w) hT hzero
  intro y
  have hy := hc y
  simp only [coefficient, evaluate_append, evaluate_scale] at hy ⊢
  linarith

/-- In particular, distinct initial strings have distinct finite-time laws. -/
theorem initial_state_identifiable (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) {x z : S}
    (heq : ∀ y, P.p T x y = P.p T z y) : x = z := by
  have hv : ∀ y, evolve P [(x, 1), (z, -1)] T y = 0 := by
    intro y
    simp [evolve, evaluate, heq y]
  have hc := finite_signed_injective P hG [(x, 1), (z, -1)] hT hv x
  by_contra hxz
  have hzx : z ≠ x := Ne.symm hxz
  simpa [coefficient, evaluate, hxz, hzx] using hc

theorem distinct_initial_states_separated (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) {x z : S} (hxz : x ≠ z) :
    ∃ y, P.p T x y ≠ P.p T z y := by
  by_contra h
  push_neg at h
  exact hxz (initial_state_identifiable P hG hT h)

/-- A finite candidate family has a finite list of distinguishing observations. -/
theorem finite_observation_separation (P : Transition G) {C : ℝ} {B : ℕ}
    (hG : Growth G C B) {T : ℝ} (hT : 0 ≤ T) (K : Finset S) :
    ∃ F : Finset S, ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
      ∃ y ∈ F, P.p T x y ≠ P.p T z y := by
  classical
  let pairs := (K ×ˢ K).filter (fun x => x.1 ≠ x.2)
  have hsep : ∀ p ∈ pairs, ∃ y, P.p T p.1 y ≠ P.p T p.2 y := by
    intro p hp
    exact distinct_initial_states_separated P hG hT (Finset.mem_filter.mp hp).2
  choose witness hwitness using hsep
  let F := pairs.attach.image (fun p => witness p.1 p.2)
  refine ⟨F, ?_⟩
  intro x hx z hz hne
  have hp : (x, z) ∈ pairs := by simp [pairs, hx, hz, hne]
  refine ⟨witness (x, z) hp, ?_, hwitness (x, z) hp⟩
  exact Finset.mem_image.mpr ⟨⟨(x, z), hp⟩, by simp, rfl⟩

end BlockIndel
