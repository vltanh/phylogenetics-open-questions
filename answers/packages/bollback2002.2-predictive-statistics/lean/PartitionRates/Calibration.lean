module

public import PartitionRates.Defs

public section

open scoped BigOperators Classical

namespace PartitionRates

variable {Outcome : Type*} [Fintype Outcome]

private noncomputable def tail (law score : Outcome → ℝ) (c : ℝ) : ℝ :=
  ∑ y, if c ≤ score y then law y else 0

private theorem tail_eq (law score : Outcome → ℝ) (c : ℝ) :
    tail law score c = above law score c + tied law score c := by
  unfold tail above tied
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  obtain h | h | h := lt_trichotomy c (score y)
  · simp [h, h.le, h.ne']
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne]

private theorem tied_pos (law score : Outcome → ℝ) (hnonneg : ∀ y, 0 ≤ law y)
    {x : Outcome} (hx : 0 < law x) : 0 < tied law score (score x) := by
  exact Finset.sum_pos' (fun y _ => hnonneg y) ⟨x, by simp, hx⟩

private theorem tail_le_above (law score : Outcome → ℝ) (hnonneg : ∀ y, 0 ≤ law y)
    {a b : ℝ} (h : a < b) : tail law score b ≤ above law score a := by
  unfold tail above
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : b ≤ score y
  · simp [hy, h.trans_le hy]
  · simp only [hy, ite_false]
    split <;> simp [hnonneg]

private theorem cutoff (law score : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ x, 0 < law x ∧ above law score (score x) ≤ α ∧ α ≤ tail law score (score x) := by
  have hmass : ∃ x, 0 < law x := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) fun y _ => hn y
    rw [hnorm] at h
    norm_num at h
  let support := Finset.univ.filter fun y => 0 < law y
  obtain ⟨x₀, hx₀, hbottom⟩ := Finset.exists_min_image support score (by
    obtain ⟨x, hx⟩ := hmass
    exact ⟨x, by simp [support, hx]⟩)
  have hlower : tail law score (score x₀) = 1 := by
    rw [← hnorm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : 0 < law y
    · simp [hbottom y (by simp [support, h])]
    · simp [le_antisymm (le_of_not_gt h) (hnonneg y)]
  let candidates := support.filter fun y => α ≤ tail law score (score y)
  obtain ⟨x, hx, htop⟩ := Finset.exists_max_image candidates score
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hlower ▸ hα1⟩⟩
  have hxpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have htail := (Finset.mem_filter.mp hx).2
  refine ⟨x, hxpos, ?_, htail⟩
  by_contra! hbad
  let greater := support.filter fun y => score x < score y
  have hex : greater.Nonempty := by
    by_contra! hempty
    have hzero : above law score (score x) = 0 := by
      unfold above
      apply Finset.sum_eq_zero
      intro y hy
      have h : ¬ 0 < law y := by
        intro hypos
        have hm : y ∈ greater := by simp [greater, support, hypos, (Finset.mem_filter.mp hy).2]
        simp [hempty] at hm
      exact le_antisymm (le_of_not_gt h) (hnonneg y)
    linarith
  obtain ⟨z, hz, hnext⟩ := Finset.exists_min_image greater score hex
  have hzpos := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hxz := (Finset.mem_filter.mp hz).2
  have heq : tail law score (score z) = above law score (score x) := by
    unfold tail above
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : 0 < law y
    · by_cases hxy : score x < score y
      · simp [hxy, hnext y (by simp [greater, support, hy, hxy])]
      · simp [hxy, (not_le_of_gt (lt_of_le_of_lt (le_of_not_gt hxy) hxz))]
    · simp [le_antisymm (le_of_not_gt hy) (hnonneg y)]
  exact hxz.not_ge (htop z (by simp [candidates, support, hzpos, heq, hbad.le]))

private theorem reject_cutoff (law score : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) {x : Outcome}
    (hleft : above law score (score x) ≤ α) (hright : α ≤ tail law score (score x))
    {y : Outcome} (hy : 0 < law y) :
    reject law score α y =
      if score x < score y then 1 else
        if score y = score x then
          (α - above law score (score x)) / tied law score (score x) else 0 := by
  have ht := tied_pos law score hnonneg hy
  simp only [reject, ht.ne', ite_false]
  obtain h | h | h := lt_trichotomy (score x) (score y)
  · have hsum := (tail_le_above law score hnonneg h).trans hleft
    rw [tail_eq] at hsum
    have hdiv : 1 ≤ (α - above law score (score y)) / tied law score (score y) :=
      (le_div_iff₀ ht).2 (by linarith)
    simp [h, min_eq_left hdiv]
  · rw [← h, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    rw [tail_eq] at hright
    have ht' : 0 < tied law score (score x) := by simpa only [← h] using ht
    have hdiv : 0 ≤ (α - above law score (score x)) / tied law score (score x) :=
      div_nonneg (sub_nonneg.mpr hleft) ht'.le
    have hdiv' : (α - above law score (score x)) / tied law score (score x) ≤ 1 :=
      (div_le_iff₀ ht').2 (by linarith)
    rw [min_eq_right hdiv', max_eq_right hdiv]
  · have hsum := hright.trans (tail_le_above law score hnonneg h)
    have hdiv : (α - above law score (score y)) / tied law score (score y) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) ht.le
    simp [h.not_gt, h.ne, min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

/-- The integrated random tie breaker gives exactly the requested level. -/
theorem exact_level (law score : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    expected law (reject law score α) = α := by
  obtain ⟨x, hx, hl, hr⟩ := cutoff law score α hnonneg hnorm hα0 hα1
  let fraction := (α - above law score (score x)) / tied law score (score x)
  have hsum : expected law (reject law score α) =
      above law score (score x) + tied law score (score x) * fraction := by
    unfold expected
    conv_rhs => rw [show above law score (score x) = _ from Finset.sum_filter ..,
      show tied law score (score x) = _ from Finset.sum_filter ..,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : 0 < law y
    · rw [reject_cutoff law score α hnonneg hl hr hy]
      obtain h | h | h := lt_trichotomy (score x) (score y)
      · simp [h, h.ne', fraction]
      · simp [h, fraction]
      · simp [h.not_gt, h.ne, fraction]
    · simp [le_antisymm (le_of_not_gt hy) (hnonneg y)]
  rw [hsum]
  dsimp [fraction]
  field_simp [(tied_pos law score hnonneg hx).ne']
  ring

/-- The full upper probability gives a conservative rejection test. -/
theorem conservative_level (law score : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    expected law (fun y => if above law score (score y) + tied law score (score y) ≤ α
      then 1 else 0) ≤ α := by
  conv_rhs => rw [← exact_level law score α hnonneg hnorm hα0 hα1]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : 0 < law y
  · apply mul_le_mul_of_nonneg_left _ (hnonneg y)
    dsimp only
    have ht := tied_pos law score hnonneg hy
    simp only [reject, ht.ne', ite_false]
    split
    · rename_i h
      have hdiv : 1 ≤ (α - above law score (score y)) / tied law score (score y) :=
        (le_div_iff₀ ht).mpr (by linarith)
      simp [min_eq_left hdiv]
    · exact le_max_left _ _
  · simp [le_antisymm (le_of_not_gt hy) (hnonneg y)]

/-- Score thresholding maximizes centered score gain over tests of equal size. -/
theorem locally_optimal (law score competitor : Outcome → ℝ) (α : ℝ)
    (hnonneg : ∀ y, 0 ≤ law y) (hnorm : ∑ y, law y = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcomp : ∀ y, 0 ≤ competitor y ∧ competitor y ≤ 1)
    (hsize : expected law competitor = α) :
    let centered := fun y => score y - expected law score
    expected law (fun y => competitor y * centered y) ≤
      expected law (fun y => reject law score α y * centered y) := by
  dsimp only
  obtain ⟨x, _, hl, hr⟩ := cutoff law score α hnonneg hnorm hα0 hα1
  have comparison :
      expected law (fun y => competitor y * (score y - score x)) ≤
        expected law (fun y => reject law score α y * (score y - score x)) := by
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : 0 < law y
    · apply mul_le_mul_of_nonneg_left _ (hnonneg y)
      dsimp only
      rw [reject_cutoff law score α hnonneg hl hr hy]
      obtain h | h | h := lt_trichotomy (score x) (score y)
      · simp only [h, ite_true, one_mul]
        exact mul_le_of_le_one_left (sub_nonneg.mpr h.le) (hcomp y).2
      · simp [h]
      · simp only [h.not_gt, h.ne, ite_false, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hcomp y).1 (sub_nonpos.mpr h.le)
    · simp [le_antisymm (le_of_not_gt hy) (hnonneg y)]
  have shift (test : Outcome → ℝ) :
      expected law (fun y => test y * (score y - expected law score)) =
        expected law (fun y => test y * (score y - score x)) +
          expected law test * (score x - expected law score) := by
    unfold expected
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [shift competitor, shift (reject law score α), hsize,
    exact_level law score α hnonneg hnorm hα0 hα1]
  exact add_le_add_left comparison _

end PartitionRates
