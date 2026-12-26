import PowerCone

noncomputable section
namespace WaldCone
open Filter Topology Set
variable {I : Type*}

def score (S : Finset I) (x : Coord I) := 1-∏i∈S,(1-x i)

def strand (x : Coord I) (r : ℝ) (i : I) : ℝ := if x i=0 then 0 else r ^ (-Real.log (x i))

theorem strand_power (x : Coord I) (nn : ∀i, 0≤x i) {r : ℝ} (hr : r∈Ioo 0 1) :
    strand x r = power x (-Real.log r) := by
  ext i
  by_cases eq : x i=0
  · simp [strand,power,eq,Real.zero_rpow (neg_pos.mpr (Real.log_neg hr.1 hr.2)).ne']
  · rw [strand,if_neg eq,power,Real.rpow_def_of_pos hr.1,Real.rpow_def_of_pos (lt_of_le_of_ne (nn i) (Ne.symm eq))]
    congr 1; ring

theorem score_continuous (S : Finset I) (x : Coord I) (box : ∀ i, x i∈Ico 0 1) :
    Continuous (fun r => score S (strand x r)) := by
  apply continuous_const.sub
  apply continuous_finset_prod
  intro i _
  by_cases eq : x i=0
  · simp [strand,eq]; exact continuous_const
  · have h : 0 < -Real.log (x i) := neg_pos.mpr (Real.log_neg (lt_of_le_of_ne (box i).1 (Ne.symm eq)) (box i).2)
    exact continuous_const.sub (by simpa [strand,eq] using (Real.continuous_rpow_const h.le))

theorem score_endpoints (S : Finset I) (x : Coord I) (box : ∀i, x i∈Ico 0 1)
    (live : ∃i∈S,0<x i) : score S (strand x 0)=0 ∧ score S (strand x 1)=1 := by
  classical
  have zero (i : I) : strand x 0 i=0 := by
    by_cases eq : x i=0
    · simp [strand,eq]
    · simp [strand,eq,Real.zero_rpow (neg_pos.mpr (Real.log_neg (lt_of_le_of_ne (box i).1 (Ne.symm eq)) (box i).2)).ne']
  obtain ⟨i,hi,pos⟩ := live
  exact ⟨by simp [score,zero],by
    rw [score,Finset.prod_eq_zero hi (show 1-strand x 1 i=0 by simp [strand,pos.ne']),sub_zero]⟩

theorem score_strict (S : Finset I) (x : Coord I) (box : ∀i, x i∈Ico 0 1)
    (live : ∃i∈S,0<x i) : StrictMonoOn (fun r => score S (strand x r)) (Ioo 0 1) := by
  intro r hr s hs rs
  have pos {i : I} (hi : x i≠0) : 0 < -Real.log (x i) :=
    neg_pos.mpr (Real.log_neg (lt_of_le_of_ne (box i).1 (Ne.symm hi)) (box i).2)
  apply sub_lt_sub_left
  apply Finset.prod_lt_prod
  · intro i _
    by_cases hi : x i=0
    · simp [strand,hi]
    · exact sub_pos.mpr (by simpa [strand,hi] using Real.rpow_lt_one hs.1.le hs.2 (pos hi))
  · intro i _
    by_cases hi : x i=0
    · simp [strand,hi]
    · apply sub_le_sub_left
      simpa [strand,hi] using Real.rpow_le_rpow hr.1.le rs.le (pos hi).le
  · obtain ⟨i,hi,v⟩ := live
    exact ⟨i,hi,sub_lt_sub_left (by simpa [strand,v.ne'] using Real.rpow_lt_rpow hr.1.le rs (pos v.ne')) _⟩

theorem unique_product_slice (S : Finset I) (x : Coord I) (box : ∀i, x i∈Ico 0 1)
    (live : ∃i∈S,0<x i) {a : ℝ} (ha : a∈Ioo 0 1) :
    ∃! t : ℝ, 0<t ∧ score S (power x t)=a := by
  have ends := score_endpoints S x box live
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc zero_le_one (score_continuous S x box).continuousOn
    (show a∈Icc _ _ by rw [ends.1,ends.2]; exact ⟨ha.1.le,ha.2.le⟩)
  change score S (strand x r)=a at eq
  have ro : r∈Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_⟩
    · rintro rfl; exact ha.1.ne (ends.1.symm.trans eq)
    · rintro rfl; exact ha.2.ne (eq.symm.trans ends.2)
  have nn := fun i => (box i).1
  refine ⟨-Real.log r,⟨neg_pos.mpr (Real.log_neg ro.1 ro.2),by rwa [←strand_power x nn ro]⟩,?_⟩
  rintro t ⟨pos,h⟩
  have inside : Real.exp (-t)∈Ioo 0 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩
  have same : Real.exp (-t)=r := (score_strict S x box live).injOn inside ro (by
    rw [strand_power x nn inside,Real.log_exp,neg_neg,h,eq])
  have logs := congrArg Real.log same
  rw [Real.log_exp] at logs
  linarith

end WaldCone
