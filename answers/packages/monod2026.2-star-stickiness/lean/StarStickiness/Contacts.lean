module

public import StarStickiness.Model
public import StarStickiness.FanExistence

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

def objective (weight r : I → ℝ) : ℝ := ∑ i, weight i * r i ^ 2

def feasible (C : Finset (Facet E)) (data : I → E → ℝ) (z : E → ℝ) (r : I → ℝ) : Prop :=
  ∀ q ∈ restrictions C, 0 ≤ slack data q z r

structure Best (C : Finset (Facet E)) (a : E) (weight : I → ℝ) (data : I → E → ℝ)
    (z : E → ℝ) (r : I → ℝ) : Prop where
  gauge : z a = 0
  admissible : feasible C data z r
  optimum : ∀ u s, feasible C data u s → objective weight r ≤ objective weight s

def binding (C : Finset (Facet E)) (data : I → E → ℝ) (z : E → ℝ) (r : I → ℝ) :=
  (restrictions C).filter (fun q => slack data q z r = 0)

omit [Fintype E] [Nonempty E] [Fintype I] in
theorem slack_line (data : I → E → ℝ) (q : Contact I E)
    (z d : E → ℝ) (r p : I → ℝ) (t : ℝ) :
    slack data q (along z d t) (along r p t) = slack data q z r + t * motion q d p := by
  rcases q with f|⟨i,e,f⟩
  · exact gap_line f z d t
  simp only [slack,motion,along]
  ring

omit [Fintype E] [Nonempty E] [Fintype I] in
theorem slack_difference (data : I → E → ℝ) (q : Contact I E)
    (u z : E → ℝ) (s r : I → ℝ) :
    slack data q u s - slack data q z r = motion q (u-z) (s-r) := by
  rcases q with f|⟨i,e,f⟩
  · exact (gap_sub f u z).symm
  simp only [slack,motion,Pi.sub_apply]
  ring

omit [Fintype E] [Nonempty E] [Fintype I] in
theorem motion_neg (q : Contact I E) (d : E → ℝ) (p : I → ℝ) :
    motion q (-d) (-p) = -motion q d p := by
  rcases q with f|⟨i,e,f⟩ <;> simp only [motion,gap,Pi.neg_apply] <;> ring

omit [Nonempty E] in
theorem feasible_iff {C : Finset (Facet E)} {data : I → E → ℝ} {z : E → ℝ} {r : I → ℝ} :
    feasible C data z r ↔ fits C z ∧ ∀ i e f, (z e-data i e)-(z f-data i f) ≤ r i := by
  constructor
  · intro h
    exact ⟨fun q hq => h (.inl q) (inl_mem_disjSum.mpr hq),
      fun i e f => sub_nonneg.mp (h (.inr (i,e,f)) (inr_mem_disjSum.mpr (mem_univ _)))⟩
  rintro ⟨hc,hr⟩ (q|⟨i,e,f⟩) hq
  · exact hc q (inl_mem_disjSum.mp hq)
  exact sub_nonneg.mpr (hr i e f)

omit [Nonempty E] in
theorem radii_feasible {C : Finset (Facet E)} (data : I → E → ℝ)
    {z : E → ℝ} (hz : fits C z) : feasible C data z (fun i => Radius (z-data i)) :=
  feasible_iff.mpr ⟨hz,fun _ => diff_le _⟩

theorem loss_upper {C : Finset (Facet E)} (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i)
    {data : I → E → ℝ} {z : E → ℝ} {r : I → ℝ} (h : feasible C data z r) :
    SampleLoss weight data z ≤ objective weight r :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_nn _) (radius_le ((feasible_iff.mp h).2 i)) 2) (hw i)

theorem Best.cone {C : Finset (Facet E)} {a : E} {weight : I → ℝ} {data : I → E → ℝ}
    {z : E → ℝ} {r : I → ℝ} (h : Best C a weight data z r) (hw : ∀ i, 0 ≤ weight i) :
    coneOptimal C weight data z :=
  fun _ hu => (loss_upper _ hw h.admissible).trans (h.optimum _ _ (radii_feasible data hu))

theorem best_exists (C : Finset (Facet E)) (a : E) (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) : ∃ z r, Best C a weight data z r := by
  obtain ⟨u,hu,h⟩ := Proofs.cone_sample_exists C weight data hw
  let z := fun e => u e - u a
  have hz : fits C z := by
    intro q hq
    unfold z
    rw [gap_shift]
    exact hu _ hq
  have he : Radius (z-u) = 0 := by
    obtain ⟨e,f,hef⟩ := radius_attained (z-u)
    rw [hef]
    simp only [Pi.sub_apply,z]
    ring
  refine ⟨z,_,⟨sub_self _,radii_feasible data hz,?_⟩⟩
  intro v s hv
  exact (sample_agree he _ _).le.trans
    ((h v (feasible_iff.mp hv).1).trans (loss_upper _ hw hv))

omit [Nonempty E] in
theorem step_feasible {C : Finset (Facet E)} {data : I → E → ℝ} {z : E → ℝ} {r : I → ℝ}
    (h : feasible C data z r) {d : E → ℝ} {p : I → ℝ}
    (hp : ∀ q ∈ binding C data z r, motion q d p = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, feasible C data (along z d t) (along r p t) := by
  apply eventually_all.mpr
  intro q
  apply eventually_all.mpr
  intro hq
  simp only [slack_line]
  rcases (h q hq).eq_or_lt with he|hlt
  · exact Eventually.of_forall fun _ => by simp [hp q (mem_filter.mpr ⟨hq,he.symm⟩),← he]
  have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun t => slack data q z r + t * motion q d p) (𝓝[>] 0)
      (𝓝 (slack data q z r)) := by
    simpa using (hl.mul_const (motion q d p)).const_add (slack data q z r)
  exact (ht.eventually_const_lt hlt).mono fun _ h' => h'.le

omit [Nonempty E] in
theorem Best.nonnegative {C : Finset (Facet E)} {a : E} {weight : I → ℝ}
    {data : I → E → ℝ} {z : E → ℝ} {r : I → ℝ} (h : Best C a weight data z r)
    {d : E → ℝ} {p : I → ℝ} (hp : ∀ q ∈ binding C data z r, motion q d p = 0) :
    0 ≤ ∑ i, weight i * r i * p i := by
  let b := 2 * ∑ i, weight i * r i * p i
  have he (t : ℝ) : objective weight (along r p t) =
      objective weight r + t * (b + t * objective weight p) := by
    simp only [objective,b,mul_sum,← sum_add_distrib,along]
    exact sum_congr rfl fun _ _ => by ring
  have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun t => b + t * objective weight p) (𝓝[>] 0) (𝓝 b) := by
    simpa using (hl.mul_const (objective weight p)).const_add b
  suffices h' : 0 ≤ b by unfold b at h';linarith
  apply ge_of_tendsto ht
  filter_upwards [step_feasible h.admissible hp,small_positive] with t hf hg
  exact nonneg_of_mul_nonneg_right
    ((le_add_iff_nonneg_right _).mp ((h.optimum _ _ hf).trans_eq (he t))) hg

omit [Nonempty E] in
theorem Best.stationary {C : Finset (Facet E)} {a : E} {weight : I → ℝ}
    {data : I → E → ℝ} {z : E → ℝ} {r : I → ℝ} (h : Best C a weight data z r) :
    faceSystem a weight data (binding C data z r) z r := by
  refine ⟨h.gauge,fun q hq => (mem_filter.mp hq).2,?_⟩
  intro d p _ hp
  have hn : ∀ q ∈ binding C data z r, motion q (-d) (-p) = 0 :=
    fun q hq => by rw [motion_neg,hp q hq,neg_zero]
  have h' := h.nonnegative hn
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,neg_nonneg] at h'
  exact h'.antisymm (h.nonnegative hp)

end StarStickinessDraft
