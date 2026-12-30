module

public import MDCAnomaly.Representatives
public import MDCAnomaly.Optimal

@[expose] public section
namespace MDCAnomaly

private theorem extremal_candidate (x y z : ℝ) :
    ∃ t, valid t ∧ taxa t = taxa reference ∧ ¬ sameTopology reference t ∧
      gap x y z t = closest x y z := by
  obtain ⟨ha, hb, hc, hd⟩ := five_gap_values x y z
  rw [closest, ← ha, ← hb, ← hc, ← hd]
  rcases min_choice (min (gap x y z firstMove) (gap x y z secondMove))
      (min (gap x y z rival) (gap x y z otherRival)) with e | e <;> rw [e]
  · rcases min_choice (gap x y z firstMove) (gap x y z secondMove) with e | e <;> rw [e]
    · refine ⟨firstMove, ?_, ?_, ?_, rfl⟩ <;>
        simp only [firstMove, reference, valid, sameTopology, taxa] <;> decide +kernel
    · refine ⟨secondMove, ?_, ?_, ?_, rfl⟩ <;>
        simp only [secondMove, reference, valid, sameTopology, taxa] <;> decide +kernel
  · rcases min_choice (gap x y z rival) (gap x y z otherRival) with e | e <;> rw [e]
    · refine ⟨rival, ?_, ?_, ?_, rfl⟩ <;>
        simp only [rival, reference, valid, sameTopology, taxa] <;> decide +kernel
    · refine ⟨otherRival, ?_, ?_, ?_, rfl⟩ <;>
        simp only [otherRival, reference, valid, sameTopology, taxa] <;> decide +kernel

theorem five_optimum (x y z : ℝ) (h : interior x y z) :
    survives false (fiveParams x y z) reference ↔ 0 ≤ closest x y z := by
  constructor
  · intro ho
    obtain ⟨t, ht, te, _, he⟩ := extremal_candidate x y z
    rw [← he]
    exact sub_nonneg.mpr (ho _ ht te).1
  · intro hc t ht te
    refine ⟨sub_nonneg.mp ?_, by simp⟩
    change 0 ≤ gap x y z t
    rcases five_alternatives x y z h t ht te with ⟨_, hz⟩ | hg | hg
    · exact le_of_eq hz.symm
    · exact hg.le
    · exact hc.trans hg

theorem five_uniqueness (x y z : ℝ) (h : interior x y z) :
    survives true (fiveParams x y z) reference ↔ 0 < closest x y z := by
  constructor
  · intro ho
    obtain ⟨t, ht, te, ne, he⟩ := extremal_candidate x y z
    rw [← he]
    obtain ⟨hl, hh⟩ := ho _ ht te
    exact sub_pos.mpr (lt_of_le_of_ne hl (fun e => ne (hh rfl e.symm)))
  · intro hc t ht te
    refine ⟨((five_optimum x y z h).mpr hc.le _ ht te).1, ?_⟩
    intro _ he
    have e : gap x y z t = 0 := sub_eq_zero.mpr he
    rcases five_alternatives x y z h t ht te with ⟨he, _⟩ | hg | hg
    · exact he
    · exact False.elim (hg.ne e.symm)
    · exact False.elim ((hc.trans_le hg).ne e.symm)

theorem five_minimum (x y z : ℝ) (h : interior x y z) :
    best (weight x y z) 5 (taxa reference) =
      expected (fiveParams x y z) reference reference + min 0 (closest x y z) := by
  have hr : valid reference := by simp only [reference, valid, taxa]; decide +kernel
  have h5 : (taxa reference).card = 5 := by decide +kernel
  have he (t : Tree) : score (weight x y z) t =
      expected (fiveParams x y z) reference t := (expected_score _ _ _).symm
  apply le_antisymm
  · have hs := best_lower (weight x y z) reference hr 5 h5.le
    obtain ⟨t, ht, te, _, hd⟩ := extremal_candidate x y z
    have hu := best_lower (weight x y z) t ht 5 (by rw [te, h5])
    rw [he] at hs
    rw [te, he] at hu
    unfold gap at hd
    rcases min_choice 0 (closest x y z) with e | e <;> rw [e] <;> linarith
  · obtain ⟨t, ht, te, hd⟩ := best_attained (weight x y z) 5 _
      (taxa_nonempty reference) h5.le
    rw [← hd, he]
    have h0 := min_le_left (0 : ℝ) (closest x y z)
    have hg := min_le_right (0 : ℝ) (closest x y z)
    rcases five_alternatives x y z h t ht te with ⟨_, hu⟩ | hu | hu <;>
      unfold gap at hu <;> linarith

theorem closest_ordered (x y z : ℝ) (h : interior x y z) (hxy : x ≤ y) :
    closest x y z = min (adjacent x y z) (remote x y z) ∧
      min (adjacent x y z) (adjacent y x z) = adjacent x y z := by
  obtain ⟨_, _, _, _, hz, hz'⟩ := h
  have a : adjacent x y z ≤ adjacent y x z := by
    have h0 : 0 ≤ 360 - 180*z + 30*z^3 := by linarith [pow_nonneg hz.le 3]
    have h1 := mul_nonneg (sub_nonneg.mpr hxy) h0
    unfold adjacent
    linarith
  have b : remote x y z ≤ remote y x z := by
    have h0 : 0 ≤ 900 + 90*z + 90*z^3 := by positivity
    have h1 := mul_nonneg (sub_nonneg.mpr hxy) h0
    unfold remote
    linarith
  simp [closest, min_eq_left a, min_eq_left b]

theorem invisible_region (x y z : ℝ) (h : interior x y z) (hxy : x ≤ y) :
    (locallyStrict x y z ∧
      (∃ t, valid t ∧ taxa t = taxa reference ∧ gap x y z t < 0)) ↔
    0 < adjacent x y z ∧ remote x y z < 0 := by
  rw [five_local x y z h, (closest_ordered x y z h hxy).2]
  refine and_congr_right fun ha => ?_
  constructor
  · rintro ⟨t, ht, te, he⟩
    by_contra! hg
    have hh := (five_optimum x y z h).mpr (by
      rw [(closest_ordered x y z h hxy).1]
      exact le_min ha.le hg)
    exact (not_lt_of_ge (sub_nonneg.mpr (hh t ht te).1)) he
  · intro hg
    obtain ⟨t, ht, te, _, hd⟩ := extremal_candidate x y z
    refine ⟨t, ht, te, ?_⟩
    rw [hd, (closest_ordered x y z h hxy).1]
    exact lt_of_le_of_lt (min_le_right _ _) hg

end MDCAnomaly
