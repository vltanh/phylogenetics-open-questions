module

public import GreedyTrace.Evaluation

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

lemma joint_partition {n : ℕ} {R C : Finset ℕ} (right : Bool) (h : C ⊆ R) :
    jointValue n right R = jointValue n right C + jointValue n right (R \ C) +
      (n : ℤ) * C.card * (R \ C).card := by
  have hs : side right R \ side right C = side right (R \ C) := by
    rw [side_sdiff, ← side_inter right h]
    ext i
    simp only [mem_sdiff, mem_inter]
    tauto
  have ht := sum_sdiff (side_mono right h) (f := fun i => matchWeight n i)
  rw [hs] at ht
  have hc : R.card = C.card + (R \ C).card := by
    rw [add_comm, card_sdiff_add_card_eq_card h]
  unfold jointValue pairValue
  rw [hc, choose_two_add]
  push_cast
  linarith

lemma joint_le {n : ℕ} {R C : Finset ℕ} (right : Bool) (h : C ⊆ R) :
    jointValue n right C + jointValue n right (R \ C) ≤ jointValue n right R := by
  rw [joint_partition right h]
  exact le_add_of_nonneg_right (by positivity)

lemma joint_upper {n : ℕ} {R : Finset ℕ} (right other : Bool) (hR : ∀ i ∈ R, i < n) :
    jointValue n right R ≤ jointValue n other R + (R.card : ℤ) * (4 * (n : ℤ)) := by
  have hle : (∑ i ∈ side right R, matchWeight n i) ≤ (R.card : ℤ) * (4 * (n : ℤ)) :=
    (sum_le_sum_of_subset_of_nonneg (side_subset right R)
      (fun i _ _ => (weight_pos n i).le)).trans (sum_weight_upper hR)
  unfold jointValue
  linarith [sum_weight_nonneg n (side other R)]

theorem partition_bound {n : ℕ} {R C : Finset ℕ} (h : C ⊆ R)
    (hR : ∀ i ∈ R, i < n) (hr : 7 ≤ R.card) :
    jointValue n false C + jointValue n true (R \ C) ≤ bestJoint n R := by
  have hc := card_sdiff_add_card_eq_card h
  by_cases hlarge : 4 ≤ C.card
  · apply le_trans _ (le_max_left _ _)
    rw [joint_partition false h]
    have hl := joint_upper (n := n) (R := R \ C) true false
      (fun i hi => hR i (mem_sdiff.mp hi).1)
    have hp : 0 ≤ (n : ℤ) * (R \ C).card * ((C.card : ℤ) - 4) :=
      mul_nonneg (by positivity) (by omega)
    linarith
  · apply le_trans _ (le_max_right _ _)
    rw [joint_partition true h]
    have hl := joint_upper (n := n) (R := C) false true (fun i hi => hR i (h hi))
    have hp : 0 ≤ (n : ℤ) * C.card * (((R \ C).card : ℤ) - 4) :=
      mul_nonneg (by positivity) (by omega)
    linarith

lemma gain_without_first {n : ℕ} {s : State} {c : Column} (h : s.nextY ≠ 0) :
    gain n s c ≤ jointValue n true c.nodes := by
  unfold gain jointValue pairValue
  apply add_le_add le_rfl
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (weight_pos n i).le)
  simp only [gainedMatches, h, ↓reduceIte]
  split
  · split
    · exact Subset.refl _
    · exact empty_subset _
  · exact empty_subset _

lemma pair_le_joint (n : ℕ) (R : Finset ℕ) (right : Bool) :
    pairValue n R ≤ jointValue n right R :=
  le_add_of_nonneg_right (sum_weight_nonneg _ _)

lemma extend_partition {n : ℕ} {R C S : Finset ℕ} {q : ℤ} (hc : C ⊆ R)
    (hs : S ⊆ R \ C) (hq : q ≤ jointValue n false S + jointValue n true ((R \ C) \ S)) :
    pairValue n C + q ≤ jointValue n false S + jointValue n true (R \ S) := by
  have hsub : C ⊆ R \ S := by
    intro i hi
    exact mem_sdiff.mpr ⟨hc hi, fun t => (mem_sdiff.mp (hs t)).2 hi⟩
  have he : (R \ S) \ C = (R \ C) \ S := by
    ext i
    simp only [mem_sdiff]
    tauto
  have hs' := joint_le (n := n) true hsub
  rw [he] at hs'
  linarith [pair_le_joint n C true]

lemma run_partition {n : ℕ} {s : State} {q : ℤ} (hr : Run n s q) :
    (s.nextY = 0 → ∃ S ⊆ s.remaining, q ≤ jointValue n false S +
      jointValue n true (s.remaining \ S)) ∧
    (s.nextY ≠ 0 → q ≤ jointValue n true s.remaining) := by
  induction hr with
  | done => simp [jointValue, pairValue, side, late]
  | step s c q hv ht ih =>
    constructor
    · intro hy
      rcases c with ⟨C, b⟩
      have hc : C ⊆ s.remaining := hv.1
      cases b
      · obtain ⟨S,hs,hq⟩ := ih.1 (by simp [after, hy])
        refine ⟨S, hs.trans sdiff_subset, ?_⟩
        simpa [gain, gainedMatches, pairValue] using extend_partition hc hs hq
      · refine ⟨C, hc, ?_⟩
        have hq : q ≤ jointValue n true (s.remaining \ C) := ih.2 (by simp [after])
        exact add_le_add (by simp [gain, gainedMatches, hy, jointValue, side, pairValue]) hq
    · intro hy
      have hpos : (after s c).nextY ≠ 0 := by unfold after; simp; omega
      exact (add_le_add (gain_without_first hy) (ih.2 hpos)).trans (joint_le true hv.1)

theorem run_optimum_bound {n : ℕ} {R : Finset ℕ} {q : ℤ} (hR : ∀ i ∈ R, i < n)
    (hr : 7 ≤ R.card) (h : Run n ⟨R, 0⟩ q) : q ≤ bestJoint n R := by
  obtain ⟨S,hs,hq⟩ := (run_partition h).1 rfl
  exact hq.trans (partition_bound hs hR hr)

lemma finish_columns {n : ℕ} {R : Finset ℕ} {C : Finset ℕ}
    (hC : C ⊆ R) (hm : PrefixState n ⟨R, 0⟩ → Minimum n ⟨R, 0⟩ ⟨C, true⟩) :
    ControlledRun n ⟨R, 0⟩ (jointValue n false C + jointValue n true (R \ C)) := by
  have ht : ControlledRun n ⟨R \ C, 1⟩ (jointValue n true (R \ C)) := by
    have hz : ControlledRun n (after ⟨R \ C, 1⟩ ⟨R \ C, true⟩) 0 := by
      simpa [after] using (ControlledRun.done (n := n))
    have he : PrefixState n ⟨R \ C, 1⟩ → Minimum n ⟨R \ C, 1⟩ ⟨R \ C, true⟩ := by
      rintro ⟨k,_,hk⟩
      simp [suffix] at hk
    have h := ControlledRun.step ⟨R \ C, 1⟩ ⟨R \ C, true⟩ 0 (by simp [Valid]) he hz
    rwa [add_zero] at h
  exact ControlledRun.step ⟨R,0⟩ ⟨C, true⟩ _ (by simp [Valid,hC]) hm ht

end

end GreedyTrace
