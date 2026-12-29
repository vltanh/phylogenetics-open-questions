module

public import MultiParent.Positive

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem positive_step (x y : ℝ) (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → 0 < (1 - t) * x + t * y := by
  by_cases h : x ≤ y
  · refine ⟨1, one_pos, ?_⟩
    intro t ht _
    linarith [mul_le_mul_of_nonneg_left h ht]
  · have hd := sub_pos.mpr (not_le.mp h)
    refine ⟨x / (x - y), div_pos hx hd, ?_⟩
    intro t _ ht
    linarith [(lt_div_iff₀ hd).mp ht]

omit [Fintype I] in
theorem common_step (S : Finset I) (x y : I → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∀ i ∈ S, 0 < mix x y t i := by
  induction S using Finset.induction with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨δ,hδ,hd⟩ := ih
    obtain ⟨ε,hε,he⟩ := positive_step _ (y i) (hx i)
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro t ht hu j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact he t ht (lt_min_iff.mp hu).2
    · exact hd t ht (lt_min_iff.mp hu).1 j h

omit [DecidableEq I] in
theorem calibration_mix (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Calibration D C b p) (hq : Calibration D C b q) (t : ℝ) :
    Calibration D C b (mix p q t) := by
  constructor
  · rw [sum_mix, hp.sum, hq.sum]
    ring
  · intro i hi
    rw [mix_pendant, hp.marked i hi, hq.marked i hi, mix, add_mul, mul_assoc, mul_assoc]

/-- Perturb toward any normalized real solution of the calibration equations. -/
theorem interior_step (D : AttachmentData I) (C : Finset I) (b u p q : I → ℝ)
    (hp : Interior D C b u p) (hq : Calibration D C b q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → Interior D C b u (mix p q t) := by
  obtain ⟨α,ha,ha'⟩ := common_step Finset.univ p q hp.pos
  obtain ⟨β,hb,hb'⟩ := common_step Finset.univ _ (weightedPendant D q) hp.pendant
  let slack (r : I → ℝ) (i : I) := r i * u i - weightedPendant D r i
  obtain ⟨γ,hg,hg'⟩ := common_step Finset.univ (slack p) (slack q)
    (fun i => sub_pos.mpr (hp.arm i))
  obtain ⟨ε,he,he'⟩ := positive_step _ (affineChild D q) hp.child
  refine ⟨min (min α β) (min γ ε), lt_min (lt_min ha hb) (lt_min hg he), ?_⟩
  intro t ht hu
  simp only [lt_min_iff] at hu
  refine ⟨calibration_mix D C b p q hp.calibration hq t,?_,?_,?_,?_⟩
  · exact fun i => ha' t ht hu.1.1 i (Finset.mem_univ i)
  · rw [mix_child]
    exact he' t ht hu.2.2
  · intro i
    rw [mix_pendant]
    exact hb' t ht hu.1.2 i (Finset.mem_univ i)
  · intro i
    have hi := hg' t ht hu.2.1 i (Finset.mem_univ i)
    simp only [mix, slack] at hi
    rw [mix_pendant, mix]
    linarith only [hi]

theorem interior_unique (D : AttachmentData I) (C : Finset I) (b u p : I → ℝ)
    (hp : Interior D C b u p) :
    (∀ q, Interior D C b u q → q = p) ↔ (∀ q, Calibration D C b q → q = p) := by
  constructor
  · intro hu q hq
    by_contra hn
    obtain ⟨δ,hd,he⟩ := interior_step D C b u p q hp hq
    have hi := hu _ (he (δ / 2) (by linarith) (by linarith))
    have hz : mix p q 0 = p := by funext i; simp [mix]
    have h := mix_injective p q (Ne.symm hn) (hi.trans hz.symm)
    linarith
  · exact fun hu q hq => hu q hq.calibration

/-- For positive coordinates the calibrated linear equations characterize
identifiability on an arbitrary specified core. -/
theorem graft_identifiable (D : AttachmentData I) (K : Core I) (C : Finset I)
    (z a b p : I → ℝ) (c : ℝ) (h : attachmentData p (graft K a b c) = D)
    (hp : PositiveGraft C z p a b c) :
    (∀ q x y e, PositiveGraft C z q x y e → attachmentData q (graft K x y e) = D →
      q = p ∧ x = a ∧ y = b ∧ e = c) ↔
    (∀ q, Calibration D C z q → q = p) := by
  have he := (positive_graft_fiber D K a b p a b p c c C z h).mp ⟨hp, h⟩
  rw [← interior_unique D C z _ p he.1]
  constructor
  · intro hu q hq
    obtain ⟨hv,hd⟩ := interior_realization D K a b p c C z q h hq
    exact (hu _ _ _ _ hv hd).1
  · intro hu q x y e hv hd
    obtain ⟨hq,hx,hy,hc⟩ := (positive_graft_fiber D K a b p x y q c e C z h).mp ⟨hv,hd⟩
    obtain rfl := hu q hq
    exact ⟨rfl, hx.trans he.2.1.symm, hy.trans he.2.2.1.symm, hc.trans he.2.2.2.symm⟩

end

end MultiParent
