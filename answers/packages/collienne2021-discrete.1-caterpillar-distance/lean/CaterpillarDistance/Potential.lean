import CaterpillarDistance.Defs

namespace CaterpillarDistance

noncomputable section

theorem bottleneck_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) (i : ι) :
    bottleneck h g ≤ max (h.height i) (g.height i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem bottleneck_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : ∃ i, bottleneck h g = max (h.height i) (g.height i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => max (h.height i) (g.height i))
  exact ⟨i,hi⟩

theorem bases_le_bottleneck {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : h.base ≤ bottleneck h g ∧ g.base ≤ bottleneck h g := by
  constructor
  · exact Finset.le_inf' _ _ (fun i _ => (h.lower i).trans (le_max_left _ _))
  · exact Finset.le_inf' _ _ (fun i _ => (g.lower i).trans (le_max_right _ _))

theorem sum_split_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    (∑ i, f i) = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
  have ha := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  have hb := Finset.sum_erase_add (Finset.univ.erase a) f
    (Finset.mem_erase.mpr ⟨Ne.symm hab,Finset.mem_univ b⟩)
  linarith

theorem abs_sub_twice_max (a x : ℝ) : |a-x| - 2*max a x = -a-x := by
  rcases le_total a x with h | h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem capped_score_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h u v : ι → ℝ) {A tu tv : ℝ}
    (hu : CapMinimum s h u A tu) (hv : CapMinimum s h v A tv) :
    (∑ i ∈ s, |h i-v i|) - 2*tv - ((∑ i ∈ s, |h i-u i|) - 2*tu)
      ≤ ∑ i ∈ s, |u i-v i| := by
  rcases hv.2.2 with hcap | ⟨i,hi,hit⟩
  · have ht : (∑ i ∈ s, |h i-v i|) ≤
        (∑ i ∈ s, |h i-u i|) + ∑ i ∈ s, |u i-v i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => abs_sub_le (h j) (u j) (v j))
    have := hu.1
    rw [hcap]
    linarith
  · have su := Finset.sum_erase_add s (fun j => |h j-u j|) hi
    have sv := Finset.sum_erase_add s (fun j => |h j-v j|) hi
    have sd := Finset.sum_erase_add s (fun j => |u j-v j|) hi
    have cu := abs_sub_twice_max (h i) (u i)
    have cv := abs_sub_twice_max (h i) (v i)
    have hu' := hu.2.1 i hi
    have ht : (∑ j ∈ s.erase i, |h j-v j|) ≤
        (∑ j ∈ s.erase i, |h j-u j|) + ∑ j ∈ s.erase i, |u j-v j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => abs_sub_le (h j) (u j) (v j))
    have hd := le_abs_self (u i-v i)
    rw [hit]
    linarith

theorem capped_score_lipschitz {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h u v : ι → ℝ) {A tu tv : ℝ}
    (hu : CapMinimum s h u A tu) (hv : CapMinimum s h v A tv) :
    |((∑ i ∈ s, |h i-v i|) - 2*tv) - ((∑ i ∈ s, |h i-u i|) - 2*tu)|
      ≤ ∑ i ∈ s, |u i-v i| := by
  have forward := capped_score_bound s h u v hu hv
  have backward := capped_score_bound s h v u hv hu
  have flip : (∑ i ∈ s, |v i-u i|) = ∑ i ∈ s, |u i-v i| := by
    exact Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)
  rw [flip] at backward
  exact abs_le.mpr ⟨by linarith,forward⟩

theorem cherry_scalar_ordered (a b x M : ℝ) (hab : a ≤ b)
    (hxM : x ≤ M) (hM : M ≤ max a x) :
    |a-x| + |b-x| + x - 2*M = |x-b| + a - 2*min a M := by
  by_cases hxa : x ≤ a
  · have hMa : M ≤ a := by simpa [max_eq_left hxa] using hM
    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonneg (sub_nonneg.mpr (hxa.trans hab)),
      abs_of_nonpos (sub_nonpos.mpr (hxa.trans hab)),min_eq_right hMa]
    ring
  · have hax : a ≤ x := le_of_lt (lt_of_not_ge hxa)
    have hMx : M = x := le_antisymm (by simpa [max_eq_right hax] using hM) hxM
    rw [hMx,min_eq_left hax,abs_of_nonpos (sub_nonpos.mpr hax),abs_sub_comm b x]
    ring

theorem cherry_scalar (a b x M : ℝ) (hxM : x ≤ M)
    (hM : M ≤ max (min a b) x) :
    |a-x| + |b-x| + x - 2*M = |x-max a b| + min a b - 2*min (min a b) M := by
  rcases le_total a b with hab | hba
  · simpa [min_eq_left hab,max_eq_right hab] using
      cherry_scalar_ordered a b x M hab hxM (by simpa [min_eq_left hab] using hM)
  · have ht := cherry_scalar_ordered b a x M hba hxM
      (by simpa [min_eq_right hba] using hM)
    simpa [min_eq_right hba,max_eq_left hba,add_comm,add_left_comm] using ht

theorem chart_cap_minimum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (h q : Profile ι) {a b : ι} (hc : InChart a b q) :
    CapMinimum ((Finset.univ.erase a).erase b) h.height q.height
      (min (h.height a) (h.height b))
      (min (min (h.height a) (h.height b)) (bottleneck h q)) := by
  let A := min (h.height a) (h.height b)
  let M := bottleneck h q
  refine ⟨min_le_left _ _,?_,?_⟩
  · intro i _
    exact (min_le_right _ _).trans (bottleneck_le h q i)
  · by_cases ham : A ≤ M
    · exact Or.inl (min_eq_left ham)
    · right
      have hma : M < A := lt_of_not_ge ham
      obtain ⟨i,hi⟩ := bottleneck_attained h q
      have hia : i ≠ a := by
        intro he
        subst i
        have hm := le_max_left (h.height a) (q.height a)
        have ha := min_le_left (h.height a) (h.height b)
        change M = max (h.height a) (q.height a) at hi
        linarith
      have hib : i ≠ b := by
        intro he
        subst i
        have hm := le_max_left (h.height b) (q.height b)
        have hb := min_le_right (h.height a) (h.height b)
        change M = max (h.height b) (q.height b) at hi
        linarith
      refine ⟨i,by simp [hia,hib],?_⟩
      exact (min_eq_right (le_of_lt hma)).trans hi

theorem potential_chart_expression {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (h q : Profile ι) {a b : ι} (hab : a ≠ b) (hc : InChart a b q) :
    formula h q = h.base + min (h.height a) (h.height b)
      + |q.base-max (h.height a) (h.height b)|
      + ((∑ i ∈ (Finset.univ.erase a).erase b, |h.height i-q.height i|)
        - 2*min (min (h.height a) (h.height b)) (bottleneck h q)) := by
  have split := sum_split_two (fun i => |h.height i-q.height i|) hab
  have hlow := (bases_le_bottleneck h q).2
  have hupp : bottleneck h q ≤ max (min (h.height a) (h.height b)) q.base := by
    rcases le_total (h.height a) (h.height b) with ha | hb
    · simpa [min_eq_left ha,hc.1] using bottleneck_le h q a
    · simpa [min_eq_right hb,hc.2] using bottleneck_le h q b
  have identity := cherry_scalar (h.height a) (h.height b) q.base
    (bottleneck h q) hlow hupp
  rw [hc.1,hc.2] at split
  unfold formula leafL1
  linarith

theorem chart_cost_expression {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : Profile ι) {a b : ι} (hab : a ≠ b)
    (hu : InChart a b u) (hv : InChart a b v) :
    chartCost u v = |u.base-v.base|
      + ∑ i ∈ (Finset.univ.erase a).erase b, |u.height i-v.height i| := by
  have split := sum_split_two (fun i => |u.height i-v.height i|) hab
  rw [hu.1,hu.2,hv.1,hv.2] at split
  unfold chartCost leafL1
  linarith

theorem potential_chart_lipschitz {ι : Type*} [Fintype ι] [Nonempty ι]
    (h u v : Profile ι) (shared : SharedChart u v) :
    |formula h v-formula h u| ≤ chartCost u v := by
  classical
  rcases shared with ⟨a,b,hab,hu,hv⟩
  rw [potential_chart_expression h v hab hv,potential_chart_expression h u hab hu,
    chart_cost_expression u v hab hu hv]
  let S := (Finset.univ.erase a).erase b
  let A := min (h.height a) (h.height b)
  let H := max (h.height a) (h.height b)
  have score := capped_score_lipschitz S h.height u.height v.height
    (chart_cap_minimum h u hu) (chart_cap_minimum h v hv)
  have first : abs (|v.base-H| - |u.base-H|) ≤ |u.base-v.base| := by
    have one := abs_sub_le v.base u.base H
    have two := abs_sub_le u.base v.base H
    rw [abs_sub_comm v.base u.base] at one
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have triangle := abs_add_le (|v.base-H|-|u.base-H|)
    (((∑ i ∈ S, |h.height i-v.height i|)-2*min A (bottleneck h v))
      - ((∑ i ∈ S, |h.height i-u.height i|)-2*min A (bottleneck h u)))
  convert (triangle.trans (add_le_add first score)) using 1 <;>
    dsimp [A,H,S] <;> congr 1 <;> ring

theorem formula_self {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : Profile ι) : formula h h = 0 := by
  have low := (bases_le_bottleneck h h).1
  rcases h.cherry with ⟨a,_,_,ha,_⟩
  have up : bottleneck h h ≤ h.base := by simpa [ha] using bottleneck_le h h a
  have he := le_antisymm up low
  simp [formula,leafL1,he]
  ring

theorem chart_walk_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : Profile ι) {u v : Profile ι} (w : ChartWalk u v) :
    formula h v-formula h u ≤ chartWalkCost w := by
  induction w with
  | nil q => simp [chartWalkCost]
  | @segment q r shared z tail ih =>
      have local_bound := (le_abs_self (formula h r-formula h q)).trans
        (potential_chart_lipschitz h q r shared)
      simp only [chartWalkCost]
      linarith

end

end CaterpillarDistance
