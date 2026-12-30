module

public import RTDMosaic.Blocks

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem a_only_starts (L t k : ℕ) (hk : 0 < k) :
    literalStarts (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C))
      (List.replicate k Base.A) = offset 1 (rawRun L k) := by
  have hw : List.replicate k Base.A ≠ [] := by simpa using hk.ne'
  have hs : (rawRun L k).Pairwise (· < ·) := by
    rw [rawRun]
    split
    · exact interval_pairwise _ _
    · exact .nil
  apply (literalStarts_pairwise _ _).eq_of_mem_iff (offset_pairwise _ _ hs)
  intro p
  rw [mem_starts_iff_window _ _ _ hw,mem_offset,List.length_replicate]
  cases p with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [window,List.replicate_succ]
  | succ p =>
    simp only [window,List.drop_succ_cons,List.drop_append,List.length_replicate,
      List.drop_replicate,List.take_append,List.take_replicate,ac_eq_a]
    by_cases h : k ≤ L
    · rw [rawRun,ite_eq_left h,mem_interval]
      omega
    · rw [rawRun,ite_eq_right h]
      simp only [List.not_mem_nil,and_false,iff_false]
      intro hq
      omega

theorem a_only_returns (L t k : ℕ) (hk : 0 < k) :
    literalReturns (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C))
      (List.replicate k Base.A) = List.replicate (L/k-1) 0 := by
  have hw : List.replicate k Base.A ≠ [] := by simpa using hk.ne'
  rw [literalReturns,ite_eq_right hw,List.length_replicate,a_only_starts L t k hk,
    greedy_shift_zero,greedy_rawRun L k hk,returnGaps_offset,returns_progression]

theorem repeated_shape (L t : ℕ) (ht : t ≤ 1) (w : DNA) (hw : w ≠ []) (hc : w ≠ [Base.C])
    (p q : ℕ) (hpq : p < q)
    (hp : p ∈ literalStarts (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C)) w)
    (hq : q ∈ literalStarts (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C)) w) :
    w = List.replicate w.length Base.A := by
  rw [mem_starts_iff_window _ _ _ hw] at hp hq
  have hk : 0 < w.length := List.length_pos_iff.mpr hw
  have hl := congrArg List.length hq
  simp only [window,List.length_take,List.length_drop,List.length_cons,
    List.length_append,List.length_replicate] at hl
  cases p with
  | zero =>
    have hhead := congrArg (List.take 1) hp
    simp only [window,List.take_take,min_eq_left (show 1 ≤ w.length by omega),List.drop_zero,List.take_succ_cons,
      List.take_zero] at hhead
    have hlen : 1 < w.length := by
      by_contra h
      rw [List.take_of_length_le (by omega)] at hhead
      exact hc hhead.symm
    cases q with
    | zero => omega
    | succ q =>
      have hhead' := congrArg (List.take 1) hq
      simp only [window,List.take_take,min_eq_left (show 1 ≤ w.length by omega),List.drop_succ_cons,
        List.drop_append_of_le_length (by rw [List.length_replicate]; omega :
          q ≤ (List.replicate L Base.A).length),List.drop_replicate] at hhead'
      rw [List.take_append_of_le_length (by simp;omega),List.take_replicate,
        min_eq_left (by omega),List.replicate_one,←hhead] at hhead'
      cases hhead'
  | succ p =>
    rw [window,List.drop_succ_cons,List.drop_append_of_le_length
        (by rw [List.length_replicate];omega),List.drop_replicate,
      List.take_append_of_le_length (by rw [List.length_replicate];omega),
      List.take_replicate,min_eq_left (by omega)] at hp
    exact hp.symm

theorem zero_feature (s w : DNA) (m : ℕ)
    (h : literalReturns s w = List.replicate m 0) : feature s w = (0,0) := by
  simp [feature,h,moments,variance,mean]

theorem block_other (L t : ℕ) (ht : t ≤ 1) (w : DNA) (hc : w ≠ [Base.C]) :
    feature (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C)) w = (0,0) := by
  by_cases hw : w = []
  · subst w
    exact zero_feature _ _ 0 (by simp [literalReturns])
  generalize he : literalStarts (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C)) w = starts
  cases starts with
  | nil => exact zero_feature _ _ 0 (by simp [-Base.A,-Base.C,literalReturns,hw,he,greedyFrom,returnGaps])
  | cons p ps =>
    cases ps with
    | nil => exact zero_feature _ _ 0 (by simp [-Base.A,-Base.C,literalReturns,hw,he,greedyFrom,returnGaps])
    | cons q qs =>
      have hpq := literalStarts_pairwise
        (Base.C :: (List.replicate L Base.A ++ List.replicate t Base.C)) w
      rw [he,List.pairwise_cons] at hpq
      have hs := repeated_shape L t ht w hw hc p q (hpq.1 q (by simp))
        (by rw [he];simp) (by rw [he];simp)
      apply zero_feature _ _ (L/w.length-1)
      exact (congrArg (literalReturns _) hs).trans
        (a_only_returns L t w.length (List.length_pos_iff.mpr hw))

/-- `prop:contrast` Every other word has zero mean and variance on both local blocks. -/
theorem zero_other (K : ℕ) (w : DNA) (hc : w ≠ [Base.C]) :
    feature (blockU K) w = (0,0) ∧ feature (blockV K) w = (0,0) := by
  constructor
  · exact block_other K 1 le_rfl w hc
  · simpa only [blockV,List.singleton_append,List.replicate_zero,List.append_nil] using
      (block_other (K+1) 0 (by decide) w hc)

/-- `prop:contrast` A transformed variance coordinate gives distance squared equal to K squared if the panel contains C and zero otherwise. -/
theorem transformed_distance (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA) (g : ℝ → ℝ) :
    transformed g panel (blockU K) (blockV K) =
      if [Base.C] ∈ panel then (K:ℝ)^2 else 0 := by
  obtain ⟨hu,hv⟩ := local_contrast K hK
  rw [transformed]
  have h : ∀ w ∈ panel, (((feature (blockU K) w).1 - (feature (blockV K) w).1)^2 +
      (g (feature (blockU K) w).2 - g (feature (blockV K) w).2)^2) =
      if w = [Base.C] then (K:ℝ)^2 else 0 := by
    intro w _
    by_cases hw : w = [Base.C]
    · subst w
      simp [-Base.C,hu,hv]
    · obtain ⟨h₁,h₂⟩ := zero_other K w hw
      simp [-Base.C,h₁,h₂,hw]
  rw [sum_congr rfl h]
  exact sum_ite_eq' panel [Base.C] (fun _ => (K:ℝ)^2)

/-- `prop:contrast` The variance feature has this exact discrepancy. -/
theorem discrepancy_exact (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA) :
    discrepancy panel (blockU K) (blockV K) =
      if [Base.C] ∈ panel then (K:ℝ)^2 else 0 := by
  exact transformed_distance K hK panel id

end RTDMosaic
