module

public import MultiParent.TreeDefs
public import MultiParent.Identifiability

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem design_row (D : AttachmentData I) (b q : I → ℝ)
    (hs : ∑ i, q i = 1) (i : I) :
    (∑ j, design D b i j * q j) = weightedPendant D q i - q i * b i +
      (D.rootAnchor i + D.rootHybrid - D.hybridAnchor i) / 2 := by
  have h (j : I) : design D b i j * q j =
      (q j * D.rootAnchor i + q j * D.rootAnchor j - q j * D.anchorPair i j) *
      (1 / 2) - (if j = i then q i * b i else 0) := by
    by_cases hji : j = i
    · subst j
      simp [design]
      ring
    · simp [design,hji]
      ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_indicator,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, weighted_constant q hs]
  unfold weightedPendant
  ring

theorem design_calibration (D : AttachmentData I) (C : Finset I) (b p q : I → ℝ)
    (hp : Calibration D C b p) :
    Calibration D C b q ↔
      (∑ j, q j = 1) ∧ ∀ i ∈ C, (∑ j, design D b i j * (q j - p j)) = 0 := by
  have h (hs : ∑ j, q j = 1) (i : I) (hi : i ∈ C) :
      (∑ j, design D b i j * (q j - p j)) = weightedPendant D q i - q i * b i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [design_row D b q hs, design_row D b p hp.sum, hp.marked i hi]
    ring
  constructor
  · intro hq
    exact ⟨hq.sum, fun i hi => (h hq.sum i hi).trans (sub_eq_zero.mpr (hq.marked i hi))⟩
  · rintro ⟨hs,hz⟩
    exact ⟨hs, fun i hi => sub_eq_zero.mp ((h hs i hi).symm.trans (hz i hi))⟩

omit [Fintype I] in
theorem short_system (R S : Finset I) (A : I → I → ℝ) (hs : R.card < S.card) :
    ∃ z : I → ℝ, (∃ j ∈ S, z j ≠ 0) ∧ ∀ i ∈ R, (∑ j ∈ S, A i j * z j) = 0 := by
  induction R using Finset.induction generalizing S A with
  | empty =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by simpa using hs : 0 < S.card)
    exact ⟨fun _ => 1, ⟨j,hj,one_ne_zero⟩, by simp⟩
  | @insert r R hr ih =>
    rw [Finset.card_insert_of_notMem hr] at hs
    by_cases hp : ∃ j ∈ S, A r j ≠ 0
    · obtain ⟨j,hj,hpiv⟩ := hp
      let B (i k : I) := A i k - A i j / A r j * A r k
      have hc : R.card < (S.erase j).card := by
        rw [Finset.card_erase_of_mem hj]
        omega
      obtain ⟨w,⟨k,hk,hw⟩,hB⟩ := ih (S.erase j) B hc
      let x := -(∑ l ∈ S.erase j, A r l * w l) / A r j
      let z (l : I) := if l = j then x else w l
      have hkj := Finset.mem_erase.mp hk
      refine ⟨z,⟨k,hkj.2,by simpa [z,hkj.1] using hw⟩,?_⟩
      have hsplit (i : I) : (∑ l ∈ S, A i l * z l) =
          (∑ l ∈ S.erase j, A i l * w l) + A i j * x := by
        rw [← Finset.sum_erase_add _ _ hj]
        congr 1
        · exact Finset.sum_congr rfl fun l hl => by simp [z,(Finset.mem_erase.mp hl).1]
        · simp [z]
      intro i hi
      rw [hsplit]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · unfold x
        field_simp
        ring
      · have he := hB i hi
        unfold B at he
        simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib] at he
        rw [← Finset.mul_sum] at he
        unfold x
        convert he using 1
        ring
    · obtain ⟨w,hw,h⟩ := ih S A (by omega)
      refine ⟨w,hw,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · apply Finset.sum_eq_zero
        intro j hj
        have hz : A i j = 0 := Classical.byContradiction fun hn => hp ⟨j,hj,hn⟩
        rw [hz,zero_mul]
      · exact h i hi

theorem incomplete_calibration (D : AttachmentData I) (C : Finset I) (b p : I → ℝ)
    (hp : Calibration D C b p) (u v : I) (hu : u ∉ C) (hv : v ∉ C) (hne : u ≠ v) :
    ∃ q, Calibration D C b q ∧ q ≠ p := by
  let A (i j : I) := if i = u then (1 : ℝ) else design D b i j
  have hsub : insert u C ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨v,Finset.mem_univ v,by simp [hv,Ne.symm hne]⟩
  obtain ⟨z,⟨k,_,hk⟩,hz⟩ := short_system _ _ A (Finset.card_lt_card hsub)
  have hsum : ∑ j, z j = 0 := by
    simpa only [A, ↓reduceIte, one_mul] using hz u (Finset.mem_insert_self u C)
  refine ⟨fun i => p i + z i, (design_calibration D C b p _ hp).mpr ⟨?_,?_⟩,?_⟩
  · rw [Finset.sum_add_distrib, hp.sum, hsum, add_zero]
  · intro i hi
    have hne' : i ≠ u := fun h => hu (h ▸ hi)
    simpa only [A, ite_eq_right hne', add_sub_cancel_left] using hz i (Finset.mem_insert_of_mem hi)
  · intro he
    have h := congrFun he k
    exact hk (by simpa using h)

end

end MultiParent
