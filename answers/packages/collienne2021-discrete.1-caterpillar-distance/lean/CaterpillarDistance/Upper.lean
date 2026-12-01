import CaterpillarDistance.Potential

namespace CaterpillarDistance

noncomputable section

theorem raised_in_chart {ι : Type*} (h : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) {a b : ι} (hc : InChart a b h) :
    InChart a b (raised h M hm) := by
  constructor <;> simp [raised,hc.1,hc.2,max_eq_right hm]

theorem middle_in_left_chart {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) {a b : ι} (hc : InChart a b h) :
    InChart a b (middle h g M hm) := by
  constructor
  · exact max_eq_right ((min_le_left _ _).trans (by simpa [hc.1] using hm))
  · exact max_eq_right ((min_le_left _ _).trans (by simpa [hc.2] using hm))

theorem middle_in_right_chart {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) (gm : g.base ≤ M) {a b : ι} (hc : InChart a b g) :
    InChart a b (middle h g M hm) := by
  constructor
  · exact max_eq_right ((min_le_right _ _).trans (by simpa [hc.1] using gm))
  · exact max_eq_right ((min_le_right _ _).trans (by simpa [hc.2] using gm))

theorem shared_raise {ι : Type*} (h : Profile ι) (M : ℝ) (hm : h.base ≤ M) :
    SharedChart h (raised h M hm) := by
  rcases h.cherry with ⟨a,b,hab,ha,hb⟩
  exact ⟨a,b,hab,⟨ha,hb⟩,raised_in_chart h M hm ⟨ha,hb⟩⟩

theorem shared_middle_left {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) : SharedChart (raised h M hm) (middle h g M hm) := by
  rcases h.cherry with ⟨a,b,hab,ha,hb⟩
  exact ⟨a,b,hab,raised_in_chart h M hm ⟨ha,hb⟩,
    middle_in_left_chart h g M hm ⟨ha,hb⟩⟩

theorem shared_middle_right {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) (gm : g.base ≤ M) :
    SharedChart (middle h g M hm) (raised g M gm) := by
  rcases g.cherry with ⟨a,b,hab,ha,hb⟩
  exact ⟨a,b,hab,middle_in_right_chart h g M hm gm ⟨ha,hb⟩,
    raised_in_chart g M gm ⟨ha,hb⟩⟩

theorem shared_lower {ι : Type*} (g : Profile ι) (M : ℝ) (gm : g.base ≤ M) :
    SharedChart (raised g M gm) g := by
  rcases shared_raise g M gm with ⟨a,b,hab,hg,hr⟩
  exact ⟨a,b,hab,hr,hg⟩

def fourPiece {ι : Type*} [Fintype ι] [Nonempty ι] (h g : Profile ι) :
    ChartWalk h g :=
  let M := bottleneck h g
  let hm := (bases_le_bottleneck h g).1
  let gm := (bases_le_bottleneck h g).2
  .segment h (raised h M hm) (shared_raise h M hm)
    (.segment (raised h M hm) (middle h g M hm) (shared_middle_left h g M hm)
      (.segment (middle h g M hm) (raised g M gm) (shared_middle_right h g M hm gm)
        (.segment (raised g M gm) g (shared_lower g M gm) (.nil g))))

theorem four_piece_scalar (x y M : ℝ) (hm : M ≤ max x y) :
    |x-max x M| + |max x M-max (min x y) M|
      + |max (min x y) M-max y M| + |max y M-y| = |x-y| := by
  rcases le_total x y with hxy | hyx
  · have hMy : M ≤ y := by simpa [max_eq_right hxy] using hm
    have hUy : max x M ≤ y := max_le hxy hMy
    simp only [min_eq_left hxy,max_eq_left hMy,sub_self,abs_zero,add_zero,zero_add]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left x M)),
      abs_of_nonpos (sub_nonpos.mpr hUy),abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · have hMx : M ≤ x := by simpa [max_eq_left hyx] using hm
    have hVx : max y M ≤ x := max_le hyx hMx
    simp only [min_eq_right hyx,max_eq_left hMx,sub_self,abs_zero,add_zero,zero_add]
    rw [abs_of_nonneg (sub_nonneg.mpr hVx),
      abs_of_nonneg (sub_nonneg.mpr (le_max_left y M)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

theorem four_piece_leaf_length {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) (M : ℝ) (hm : h.base ≤ M) (gm : g.base ≤ M)
    (below : ∀ i, M ≤ max (h.height i) (g.height i)) :
    leafL1 h (raised h M hm) + leafL1 (raised h M hm) (middle h g M hm)
      + leafL1 (middle h g M hm) (raised g M gm) + leafL1 (raised g M gm) g
      = leafL1 h g := by
  unfold leafL1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ =>
    four_piece_scalar (h.height i) (g.height i) M (below i))

theorem four_piece_cost {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : chartWalkCost (fourPiece h g) = formula h g := by
  have hm := (bases_le_bottleneck h g).1
  have gm := (bases_le_bottleneck h g).2
  have hs := four_piece_leaf_length h g (bottleneck h g) hm gm (bottleneck_le h g)
  simp only [fourPiece,chartWalkCost,chartCost,raised,middle,sub_self,abs_zero,
    sub_zero,add_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonneg (sub_nonneg.mpr gm)]
  unfold formula
  unfold raised middle at hs
  linarith

theorem chart_distance_formula {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : chartDistance h g = formula h g := by
  let S := {r : ℝ | ∃ w : ChartWalk h g, chartWalkCost w = r}
  have mem : formula h g ∈ S := ⟨fourPiece h g,four_piece_cost h g⟩
  have lower : ∀ r ∈ S, formula h g ≤ r := by
    intro r hr
    rcases hr with ⟨w,rfl⟩
    have bound := chart_walk_lower h w
    simpa [formula_self] using bound
  have bounded : BddBelow S := ⟨formula h g,lower⟩
  exact le_antisymm (csInf_le bounded mem) (le_csInf ⟨_,mem⟩ lower)

theorem formula_nonnegative {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : 0 ≤ formula h g := by
  have costs : ∀ {u v : Profile ι}, SharedChart u v → 0 ≤ chartCost u v := by
    intro u v shared
    classical
    rcases shared with ⟨a,b,hab,hu,hv⟩
    rw [chart_cost_expression u v hab hu hv]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have walk : ∀ {u v : Profile ι} (w : ChartWalk u v), 0 ≤ chartWalkCost w := by
    intro u v w
    induction w with
    | nil _ => exact le_rfl
    | segment _ _ shared _ ih => exact add_nonneg (costs shared) ih
  rw [← four_piece_cost]
  exact walk (fourPiece h g)

theorem formula_shared_chart {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) (shared : SharedChart h g) : formula h g = chartCost h g := by
  rcases shared with ⟨a,b,_,hh,hg⟩
  have hlo := bases_le_bottleneck h g
  have hup : bottleneck h g ≤ max h.base g.base := by
    simpa [hh.1,hg.1] using bottleneck_le h g a
  have heq : bottleneck h g = max h.base g.base :=
    le_antisymm hup (max_le hlo.1 hlo.2)
  have scalar := abs_sub_twice_max h.base g.base
  unfold formula chartCost
  rw [heq]
  linarith

end

end CaterpillarDistance
