import Mathlib

/-! Standalone complete proof replay, including the attributed companion transfer.
The supplied audit lists the exported proof targets. -/

/- Source module: CaterpillarDistance.Defs -/
/-! Physical caterpillar profiles and the finite cherry-chart path model.
The minimum attachment height occurs at least twice. Tied refinements are
already identified, because a physical profile records labelled leaf heights. -/
namespace CaterpillarDistance

noncomputable section

structure Profile (ι : Type*) where
  height : ι → ℝ
  base : ℝ
  nonnegative : 0 ≤ base
  lower : ∀ i, base ≤ height i
  cherry : ∃ a b, a ≠ b ∧ height a = base ∧ height b = base

def InChart {ι : Type*} (a b : ι) (h : Profile ι) : Prop :=
  h.height a = h.base ∧ h.height b = h.base

def SharedChart {ι : Type*} (h g : Profile ι) : Prop :=
  ∃ a b, a ≠ b ∧ InChart a b h ∧ InChart a b g

def leafL1 {ι : Type*} [Fintype ι] (h g : Profile ι) : ℝ :=
  ∑ i, |h.height i - g.height i|

def chartCost {ι : Type*} [Fintype ι] (h g : Profile ι) : ℝ :=
  leafL1 h g - |h.base - g.base|

def bottleneck {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => max (h.height i) (g.height i))

def formula {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : ℝ :=
  leafL1 h g - 2 * bottleneck h g + h.base + g.base

inductive ChartWalk {ι : Type*} : Profile ι → Profile ι → Type _
  | nil (h : Profile ι) : ChartWalk h h
  | segment (h g : Profile ι) (shared : SharedChart h g)
      {z : Profile ι} (tail : ChartWalk g z) : ChartWalk h z

def chartWalkCost {ι : Type*} [Fintype ι] {h g : Profile ι} :
    ChartWalk h g → ℝ
  | .nil _ => 0
  | .segment h g _ tail => chartCost h g + chartWalkCost tail

def chartDistance {ι : Type*} [Fintype ι] (h g : Profile ι) : ℝ :=
  sInf {r | ∃ w : ChartWalk h g, chartWalkCost w = r}

def raised {ι : Type*} (h : Profile ι) (M : ℝ) (hm : h.base ≤ M) : Profile ι where
  height i := max (h.height i) M
  base := M
  nonnegative := h.nonnegative.trans hm
  lower i := le_max_right _ _
  cherry := by
    rcases h.cherry with ⟨a,b,hab,ha,hb⟩
    exact ⟨a,b,hab,by simp [ha,max_eq_right hm],by simp [hb,max_eq_right hm]⟩

def middle {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) : Profile ι where
  height i := max (min (h.height i) (g.height i)) M
  base := M
  nonnegative := h.nonnegative.trans hm
  lower i := le_max_right _ _
  cherry := by
    rcases h.cherry with ⟨a,b,hab,ha,hb⟩
    refine ⟨a,b,hab,?_,?_⟩
    · exact max_eq_right ((min_le_left _ _).trans (by simpa [ha] using hm))
    · exact max_eq_right ((min_le_left _ _).trans (by simpa [hb] using hm))

/-- A capped minimum, including the cap as an actual candidate. It handles an
empty set of non-cherry leaves without a separate two-leaf convention. -/
def CapMinimum {ι : Type*} (s : Finset ι) (h q : ι → ℝ) (A t : ℝ) : Prop :=
  t ≤ A ∧ (∀ i ∈ s, t ≤ max (h i) (q i)) ∧
  (t = A ∨ ∃ i ∈ s, t = max (h i) (q i))

end

end CaterpillarDistance

/- Source module: CaterpillarDistance.Atlas -/
/-!
Concrete ranked-caterpillar chambers in the profile model.  A permutation
orders the leaf attachments; its first two leaves share the lowest clock.
The remaining n+1 entries are exactly the internal clocks.  These lemmas
supply the cover, chart containment, norms, and equal-height identifications
used with the standard subdivision invariance of polyhedral length metrics.
The latter general geometric theorem is an explicit background boundary.
-/

noncomputable section
open scoped BigOperators

namespace CaterpillarDistance

abbrev FineOrder (n : ℕ) := Equiv.Perm (Fin (n + 2))

def InFine {n : ℕ} (o : FineOrder n) (h : Profile (Fin (n + 2))) : Prop :=
  Monotone (h.height ∘ o)

def fineClocks {n : ℕ} (o : FineOrder n) (h : Profile (Fin (n + 2))) :
    Fin (n + 1) → ℝ := fun i => h.height (o i.succ)

def fineCost {n : ℕ} (o : FineOrder n) (h g : Profile (Fin (n + 2))) : ℝ :=
  ∑ i, |fineClocks o h i - fineClocks o g i|

theorem fine_first_minimum {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) : h.height (o 0) = h.base := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.cherry
  apply le_antisymm _ (h.lower _)
  have hv := ho (Fin.zero_le (o.symm a))
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, ha] using hv

theorem fine_second_minimum {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) :
    h.height (o (0 : Fin (n + 1)).succ) = h.base := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.cherry
  have hne : (o.symm a).val ≠ (o.symm b).val := by
    intro heq
    apply hab
    exact o.symm.injective (Fin.ext heq)
  have hidx : (0 : Fin (n + 1)).succ ≤ o.symm a ∨
      (0 : Fin (n + 1)).succ ≤ o.symm b := by
    change 1 ≤ (o.symm a).val ∨ 1 ≤ (o.symm b).val
    omega
  apply le_antisymm _ (h.lower _)
  rcases hidx with hi | hi
  · have hv := ho hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, ha] using hv
  · have hv := ho hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, hb] using hv

/-- Every physical profile lies in a concrete weakly ordered ranked chamber. -/
theorem fine_cover {n : ℕ} (h : Profile (Fin (n + 2))) :
    ∃ o : FineOrder n, InFine o h :=
  ⟨Tuple.sort h.height, Tuple.monotone_sort h.height⟩

theorem fine_order_cherry_distinct {n : ℕ} (o : FineOrder n) :
    o 0 ≠ o (0 : Fin (n + 1)).succ := by
  intro h
  have heq := o.injective h
  have hv := congrArg Fin.val heq
  simp only [Fin.val_zero, Fin.val_succ] at hv
  omega

/-- A ranked chamber is contained in its designated coarse cherry chart. -/
theorem fine_in_cherry_chart {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) :
    InChart (o 0) (o (0 : Fin (n + 1)).succ) h :=
  ⟨fine_first_minimum ho, fine_second_minimum ho⟩

theorem fine_shared_chart {n : ℕ} {o : FineOrder n}
    {h g : Profile (Fin (n + 2))} (hh : InFine o h) (hg : InFine o g) :
    SharedChart h g :=
  ⟨o 0, o (0 : Fin (n + 1)).succ, fine_order_cherry_distinct o,
    fine_in_cherry_chart hh, fine_in_cherry_chart hg⟩

/-- The chart cost counts each internal clock once, including the cherry clock. -/
theorem fine_cost_eq_chartCost {n : ℕ} {o : FineOrder n}
    {h g : Profile (Fin (n + 2))} (hh : InFine o h) (hg : InFine o g) :
    fineCost o h g = chartCost h g := by
  have hsum : leafL1 h g =
      ∑ i : Fin (n + 2), |h.height (o i) - g.height (o i)| := by
    exact (Equiv.sum_comp o (fun i => |h.height i - g.height i|)).symm
  rw [chartCost, hsum, Fin.sum_univ_succ, fine_first_minimum hh,
    fine_first_minimum hg]
  unfold fineCost fineClocks
  ring

/-- Concrete convex interpolation in a fixed fine chamber. -/
def fineBlend {n : ℕ} (o : FineOrder n) (h g : Profile (Fin (n + 2)))
    (hh : InFine o h) (hg : InFine o g) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Profile (Fin (n + 2)) where
  height i := (1 - t) * h.height i + t * g.height i
  base := (1 - t) * h.base + t * g.base
  nonnegative := add_nonneg (mul_nonneg (by linarith) h.nonnegative)
    (mul_nonneg ht0 g.nonnegative)
  lower i := add_le_add
    (mul_le_mul_of_nonneg_left (h.lower i) (by linarith))
    (mul_le_mul_of_nonneg_left (g.lower i) ht0)
  cherry := by
    refine ⟨o 0, o (0 : Fin (n + 1)).succ, fine_order_cherry_distinct o, ?_, ?_⟩
    · rw [fine_first_minimum hh, fine_first_minimum hg]
    · rw [fine_second_minimum hh, fine_second_minimum hg]

theorem fineBlend_inFine {n : ℕ} (o : FineOrder n)
    (h g : Profile (Fin (n + 2))) (hh : InFine o h) (hg : InFine o g)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InFine o (fineBlend o h g hh hg t ht0 ht1) := by
  intro i j hij
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hh hij) (by linarith))
    (mul_le_mul_of_nonneg_left (hg hij) ht0)

def swapFineOrder {n : ℕ} (o : FineOrder n) (i j : Fin (n + 2)) : FineOrder n :=
  (Equiv.swap i j).trans o

/-- At an equal-height face, swapping the relevant labels changes no physical
attachment.  Adjacent swaps give the ordinary ranked-caterpillar face gluings. -/
theorem equal_height_swap {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (i j : Fin (n + 2))
    (heq : h.height (o i) = h.height (o j)) :
    h.height ∘ swapFineOrder o i j = h.height ∘ o := by
  funext k
  by_cases hki : k = i
  · subst k
    simpa [swapFineOrder] using heq.symm
  · by_cases hkj : k = j
    · subst k
      simpa [swapFineOrder] using heq
    · simp [swapFineOrder, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem equal_height_swap_inFine {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (i j : Fin (n + 2))
    (ho : InFine o h) (heq : h.height (o i) = h.height (o j)) :
    InFine (swapFineOrder o i j) h := by
  unfold InFine
  rw [equal_height_swap o h i j heq]
  exact ho

end CaterpillarDistance

end

/- Source module: CaterpillarDistance.Potential -/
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

/- Source module: CaterpillarDistance.Upper -/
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

/- Source module: CaterpillarDistance.Subdivision -/
/-! A concrete fine-chamber walk and its reduction to cherry charts.
The sole external geometry principle below is a generic finite affine cover
of the real unit interval. No caterpillar metric identity is a premise. -/
namespace CaterpillarDistance

noncomputable section

abbrev UnitTime := Set.Icc (0 : ℝ) 1
def timeZero : UnitTime := ⟨0,by simp⟩
def timeOne : UnitTime := ⟨1,by simp⟩

inductive CoveredWalk {C : Type*} (P : C → UnitTime → Prop) :
    UnitTime → UnitTime → Type _
  | nil (t : UnitTime) : CoveredWalk P t t
  | segment (c : C) (t u : UnitTime) (ordered : t.val ≤ u.val)
      (ht : P c t) (hu : P c u) {z : UnitTime}
      (tail : CoveredWalk P u z) : CoveredWalk P t z

/-- Standard finite subdivision of a compact interval by closed affine cells.
The cells are intersections of finitely many closed half-lines. This general
background principle can equivalently be proved by sorting their boundary
points; it contains no tree, path-metric, or distance-formula hypothesis. -/
def AffineIntervalSubdivision : Prop :=
  ∀ (C I : Type) [Fintype C] [Fintype I] (a b : C → I → ℝ),
    (∀ t : UnitTime, ∃ c, ∀ i, a c i * t.val + b c i ≤ 0) →
    Nonempty (CoveredWalk (fun c t => ∀ i, a c i * t.val + b c i ≤ 0)
      timeZero timeOne)

inductive FineWalk {n : ℕ} : Profile (Fin (n+2)) → Profile (Fin (n+2)) → Type
  | nil (h : Profile (Fin (n+2))) : FineWalk h h
  | segment (o : FineOrder n) (h g : Profile (Fin (n+2)))
      (hh : InFine o h) (hg : InFine o g) {z : Profile (Fin (n+2))}
      (tail : FineWalk g z) : FineWalk h z

def fineWalkCost {n : ℕ} {h g : Profile (Fin (n+2))} : FineWalk h g → ℝ
  | .nil _ => 0
  | .segment o h g _ _ tail => fineCost o h g + fineWalkCost tail

def fineDistance {n : ℕ} (h g : Profile (Fin (n+2))) : ℝ :=
  sInf {r | ∃ w : FineWalk h g, fineWalkCost w = r}

def FineWalk.append {n : ℕ} {h g z : Profile (Fin (n+2))} :
    FineWalk h g → FineWalk g z → FineWalk h z
  | .nil _, q => q
  | .segment o h r hh hr tail, q => .segment o h r hh hr (tail.append q)

theorem fine_append_cost {n : ℕ} {h g z : Profile (Fin (n+2))}
    (p : FineWalk h g) (q : FineWalk g z) :
    fineWalkCost (p.append q) = fineWalkCost p + fineWalkCost q := by
  induction p with
  | nil _ => simp [FineWalk.append,fineWalkCost]
  | segment _ _ _ _ _ _ ih => simp [FineWalk.append,fineWalkCost,ih,add_assoc]

def FineWalk.toChart {n : ℕ} {h g : Profile (Fin (n+2))} :
    FineWalk h g → ChartWalk h g
  | .nil h => .nil h
  | .segment _ h g hh hg tail => .segment h g (fine_shared_chart hh hg) tail.toChart

theorem fine_to_chart_cost {n : ℕ} {h g : Profile (Fin (n+2))}
    (p : FineWalk h g) : chartWalkCost p.toChart = fineWalkCost p := by
  induction p with
  | nil _ => rfl
  | segment _ _ _ hh hg _ ih =>
      simp only [FineWalk.toChart,chartWalkCost,fineWalkCost,ih,
        fine_cost_eq_chartCost hh hg]

theorem profile_ext {ι : Type*} {h g : Profile ι} (he : h.height = g.height) : h = g := by
  have hb : h.base = g.base := by
    rcases h.cherry with ⟨a,_,_,ha,_⟩
    rcases g.cherry with ⟨b,_,_,gb,_⟩
    have lower_h := h.lower b
    have lower_g := g.lower a
    rw [he,gb] at lower_h
    rw [← he,ha] at lower_g
    exact le_antisymm lower_h lower_g
  cases h
  cases g
  cases he
  cases hb
  rfl

def affine (x y t : ℝ) : ℝ := (1-t)*x+t*y

def chartBlend {ι : Type*} (h g : Profile ι) (shared : SharedChart h g)
    (t : UnitTime) : Profile ι where
  height i := affine (h.height i) (g.height i) t.val
  base := affine h.base g.base t.val
  nonnegative := add_nonneg (mul_nonneg (by linarith [t.property.2]) h.nonnegative)
    (mul_nonneg t.property.1 g.nonnegative)
  lower i := add_le_add
    (mul_le_mul_of_nonneg_left (h.lower i) (by linarith [t.property.2]))
    (mul_le_mul_of_nonneg_left (g.lower i) t.property.1)
  cherry := by
    rcases shared with ⟨a,b,hab,ha,hb⟩
    exact ⟨a,b,hab,by rw [ha.1,hb.1],by rw [ha.2,hb.2]⟩

theorem chartBlend_zero {ι : Type*} (h g : Profile ι) (shared : SharedChart h g) :
    chartBlend h g shared timeZero = h := by
  apply profile_ext
  funext i
  simp [chartBlend,affine,timeZero]

theorem chartBlend_one {ι : Type*} (h g : Profile ι) (shared : SharedChart h g) :
    chartBlend h g shared timeOne = g := by
  apply profile_ext
  funext i
  simp [chartBlend,affine,timeOne]

theorem affine_sub (x y t u : ℝ) : affine x y t-affine x y u = (u-t)*(x-y) := by
  unfold affine
  ring

theorem chartBlend_cost {ι : Type*} [Fintype ι] (h g : Profile ι)
    (shared : SharedChart h g) (t u : UnitTime) (htu : t.val ≤ u.val) :
    chartCost (chartBlend h g shared t) (chartBlend h g shared u)
      = (u.val-t.val)*chartCost h g := by
  change (∑ i, |affine (h.height i) (g.height i) t.val
      - affine (h.height i) (g.height i) u.val|)
    - |affine h.base g.base t.val-affine h.base g.base u.val|
      = (u.val-t.val)*chartCost h g
  simp_rw [affine_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr htu)]
  rw [← Finset.mul_sum]
  unfold chartCost leafL1
  ring

def orderSlope {n : ℕ} (h g : Profile (Fin (n+2)))
    (o : FineOrder n) (ij : Fin (n+2) × Fin (n+2)) : ℝ :=
  if ij.1 ≤ ij.2 then (g.height (o ij.1)-h.height (o ij.1))
    - (g.height (o ij.2)-h.height (o ij.2)) else 0

def orderIntercept {n : ℕ} (h : Profile (Fin (n+2)))
    (o : FineOrder n) (ij : Fin (n+2) × Fin (n+2)) : ℝ :=
  if ij.1 ≤ ij.2 then h.height (o ij.1)-h.height (o ij.2) else 0

theorem affine_order_iff {n : ℕ} (h g : Profile (Fin (n+2)))
    (shared : SharedChart h g) (o : FineOrder n) (t : UnitTime) :
    (∀ ij, orderSlope h g o ij*t.val+orderIntercept h o ij ≤ 0)
      ↔ InFine o (chartBlend h g shared t) := by
  constructor
  · intro hall i j hij
    have ht := hall (i,j)
    simp only [orderSlope,orderIntercept,if_pos hij] at ht
    change affine (h.height (o i)) (g.height (o i)) t.val
      ≤ affine (h.height (o j)) (g.height (o j)) t.val
    unfold affine
    nlinarith
  · intro ho ij
    by_cases hij : ij.1 ≤ ij.2
    · have ht := ho hij
      change affine (h.height (o ij.1)) (g.height (o ij.1)) t.val
        ≤ affine (h.height (o ij.2)) (g.height (o ij.2)) t.val at ht
      simp only [orderSlope,orderIntercept,if_pos hij]
      unfold affine at ht
      nlinarith
    · simp [orderSlope,orderIntercept,hij]

def refineCovered {n : ℕ} (h g : Profile (Fin (n+2))) (shared : SharedChart h g)
    {t u : UnitTime} :
    CoveredWalk (fun o t => ∀ ij, orderSlope h g o ij*t.val+orderIntercept h o ij ≤ 0) t u
      → FineWalk (chartBlend h g shared t) (chartBlend h g shared u)
  | .nil t => .nil (chartBlend h g shared t)
  | .segment o t v _ ht hv tail =>
      .segment o (chartBlend h g shared t) (chartBlend h g shared v)
        ((affine_order_iff h g shared o t).mp ht)
        ((affine_order_iff h g shared o v).mp hv) (refineCovered h g shared tail)

theorem refineCovered_cost {n : ℕ} (h g : Profile (Fin (n+2)))
    (shared : SharedChart h g) {t u : UnitTime}
    (p : CoveredWalk (fun o t => ∀ ij,
      orderSlope h g o ij*t.val+orderIntercept h o ij ≤ 0) t u) :
    fineWalkCost (refineCovered h g shared p) = (u.val-t.val)*chartCost h g := by
  induction p with
  | nil _ => simp [refineCovered,fineWalkCost]
  | @segment o t v htv ht hv z tail ih =>
      simp only [refineCovered,fineWalkCost]
      rw [fine_cost_eq_chartCost,chartBlend_cost h g shared t v htv,ih]
      · ring
      · exact (affine_order_iff h g shared o t).mp ht
      · exact (affine_order_iff h g shared o v).mp hv

theorem chart_segment_refines (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (h g : Profile (Fin (n+2))) (shared : SharedChart h g) :
    ∃ p : FineWalk h g, fineWalkCost p = chartCost h g := by
  have cover : ∀ t : UnitTime, ∃ o, ∀ ij,
      orderSlope h g o ij*t.val+orderIntercept h o ij ≤ 0 := by
    intro t
    obtain ⟨o,ho⟩ := fine_cover (chartBlend h g shared t)
    exact ⟨o,(affine_order_iff h g shared o t).mpr ho⟩
  obtain ⟨p⟩ := subdivision (FineOrder n) (Fin (n+2) × Fin (n+2))
    (orderSlope h g) (orderIntercept h) cover
  have hc := refineCovered_cost h g shared p
  have witness : ∃ w : FineWalk (chartBlend h g shared timeZero)
      (chartBlend h g shared timeOne), fineWalkCost w = chartCost h g := by
    exact ⟨refineCovered h g shared p,by simpa [timeZero,timeOne] using hc⟩
  rw [chartBlend_zero, chartBlend_one] at witness
  exact witness

theorem chart_walk_refines (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {h g : Profile (Fin (n+2))} (p : ChartWalk h g) :
    ∃ q : FineWalk h g, fineWalkCost q = chartWalkCost p := by
  induction p with
  | nil h => exact ⟨.nil h,rfl⟩
  | segment h r shared tail ih =>
      obtain ⟨first,hfirst⟩ := chart_segment_refines subdivision h r shared
      obtain ⟨last,hlast⟩ := ih
      exact ⟨first.append last,by rw [fine_append_cost,hfirst,hlast]; rfl⟩

theorem fine_distance_eq_chart (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (h g : Profile (Fin (n+2))) : fineDistance h g = chartDistance h g := by
  unfold fineDistance chartDistance
  congr 1
  ext r
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.toChart,fine_to_chart_cost p⟩
  · rintro ⟨p,rfl⟩
    exact chart_walk_refines subdivision p

theorem caterpillar_l1_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (h g : Profile (Fin (n+2))) : fineDistance h g = formula h g := by
  rw [fine_distance_eq_chart subdivision,chart_distance_formula]

end

end CaterpillarDistance

/- Source module: TimeTreeLimit.Defs -/
/-! Canonical definitions for the finite chamber-walk model and clock program.
The chamber relation is instantiated by consecutive-rank NNI/rank adjacency.
All coordinates use zero-based occupied ranks. -/
namespace TimeTreeLimit

noncomputable section

abbrev Clock (N : ℕ) := Fin N → ℝ
abbrev IClock (N : ℕ) := Fin N → ℤ
abbrev Slot (N : ℕ) := {i : ℕ // i + 1 < N}

def Slot.lo {N : ℕ} (i : Slot N) : Fin N := ⟨i.1, by have := i.2; omega⟩
def Slot.hi {N : ℕ} (i : Slot N) : Fin N := ⟨i.1 + 1, i.2⟩

def Cone {N : ℕ} (u : Clock N) : Prop :=
  (∀ i, 0 ≤ u i) ∧ Monotone u

def IValid {N : ℕ} (u : IClock N) : Prop :=
  (∀ i, (i.val : ℤ) + 1 ≤ u i) ∧
  (∀ i j, i ≤ j → u i + (j.val : ℤ) - (i.val : ℤ) ≤ u j)

def l1 {N : ℕ} (u v : Clock N) : ℝ := ∑ i, |u i - v i|
def l2 {N : ℕ} (u v : Clock N) : ℝ := Real.sqrt (∑ i, (u i - v i)^2)
def il1 {N : ℕ} (u v : IClock N) : ℝ :=
  ∑ i, |(u i : ℝ) - (v i : ℝ)|

def stair {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => u i + (i.val : ℝ) * δ
def embed {N : ℕ} (δ : ℝ) (u : IClock N) : Clock N :=
  fun i => δ * (u i : ℝ)
def slack {N : ℕ} (δ : ℝ) (u : IClock N) : Clock N :=
  fun i => δ * ((u i : ℝ) - (i.val : ℝ))
def quantize {N : ℕ} (δ : ℝ) (u : Clock N) : IClock N :=
  fun i => Int.floor (u i / δ) + (i.val : ℤ) + 1
def roundedSlack {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  slack δ (quantize δ u)

/-- Finite walks in the actual glued chamber model. A segment lies in one
ordered-time cone; a facet step changes the ranked chamber at an equal-time face. -/
inductive Walk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × Clock N) → (C × Clock N) → Type _
  | nil (c : C) (u : Clock N) (hu : Cone u) : Walk Adj (c,u) (c,u)
  | segment (c : C) (u v : Clock N) (hu : Cone u) (hv : Cone v)
      {z : C × Clock N} (tail : Walk Adj (c,v) z) : Walk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : Clock N) (hu : Cone u)
      (tie : u i.lo = u i.hi) (edge : Adj i c d)
      {z : C × Clock N} (tail : Walk Adj (d,u) z) : Walk Adj (c,u) z

def walkCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y} : Walk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .segment _ u v _ _ tail => norm u v + walkCost norm tail
  | .facet _ _ _ _ _ _ _ tail => walkCost norm tail

def walkSegments {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℕ := by
  induction w with
  | nil => exact 0
  | segment _ _ _ _ _ _ n => exact n + 1
  | facet _ _ _ _ _ _ _ _ n => exact n

def walkFacets {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℕ := by
  induction w with
  | nil => exact 0
  | segment _ _ _ _ _ _ n => exact n
  | facet _ _ _ _ _ _ _ _ n => exact n + 1

def distance {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (norm : Clock N → Clock N → ℝ) (x y : C × Clock N) : ℝ :=
  sInf {r | ∃ w : Walk Adj x y, walkCost norm w = r}

/-- Integer-grid walks with exact Manhattan segments. Each such segment
expands to ordinary unit length moves, so this is a compact DCT path model. -/
inductive GridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : GridWalk Adj (c,u) (c,u)
  | segment (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      {z : C × IClock N} (tail : GridWalk Adj (c,v) z) : GridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : GridWalk Adj (d,u) z) : GridWalk Adj (c,u) z

def gridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → ℝ
  | .nil _ _ _ => 0
  | .segment _ u v _ _ tail => il1 u v + gridCost tail
  | .facet _ _ _ _ _ _ _ tail => 1 + gridCost tail

/-- Topology is determined by the ranked FindPath schedule, independently of
clock values. A crossing lowers the active MRCA by one occupied rank. -/
inductive Event (N : ℕ)
  | raise (i : Fin N)
  | cross (i : Slot N)
  | settle (i : Fin N)

def stepClock {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) : Clock N :=
  match e with
  | .raise i => fun j => if i ≤ j then max (u j) (v i + ((j.val : ℝ) - i.val)*δ) else u j
  | .cross i => Function.update u i.hi (u i.lo + δ)
  | .settle i => Function.update u i (v i)

def stepCost {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) : ℝ :=
  match e with
  | .raise _ => ∑ j, (stepClock δ e u v j - u j)
  | .cross i => u i.hi - u i.lo
  | .settle i => u i - v i

def crossings {N : ℕ} : List (Event N) → ℕ
  | [] => 0
  | .cross _ :: es => crossings es + 1
  | _ :: es => crossings es

def eventCross {N : ℕ} : Event N → ℝ
  | .cross _ => 1
  | _ => 0

def execute {N : ℕ} (δ : ℝ) : List (Event N) → Clock N → Clock N → Clock N × ℝ
  | [], u, _ => (u,0)
  | e::es, u, v =>
      let tail := execute δ es (stepClock δ e u v) v
      (tail.1, stepCost δ e u v + tail.2)

def value {N : ℕ} (es : List (Event N)) (u v : Clock N) : ℝ :=
  (execute 0 es u v).2

/-- The standard coalescent-chain encoding of an actual ranked tree. Each
partition is the set of extant lineages after a specified number of merges. -/
abbrev Taxa (N : ℕ) := Fin (N+1)
abbrev Lineages (N : ℕ) := Finset (Finset (Taxa N))

def LineagePartition {N : ℕ} (p : Lineages N) : Prop :=
  (∀ A ∈ p, A.Nonempty) ∧
  (∀ A ∈ p, ∀ B ∈ p, A ≠ B → Disjoint A B) ∧
  p.biUnion id = Finset.univ

def Merge {N : ℕ} (p q : Lineages N) : Prop :=
  ∃ A ∈ p, ∃ B ∈ p, A ≠ B ∧ q = insert (A ∪ B) ((p.erase A).erase B)

structure RankedChamber (N : ℕ) where
  chain : Fin (N+1) → Lineages N
  partitions : ∀ i, LineagePartition (chain i)
  first : chain ⟨0,by omega⟩ = Finset.univ.image (fun a : Taxa N => {a})
  last : chain ⟨N,by omega⟩ = {Finset.univ}
  merges : ∀ i : Fin N,
    Merge (chain ⟨i.val,by omega⟩) (chain ⟨i.val+1,by omega⟩)

/-- Consecutive-rank NNI/rank adjacency: the two maximal coalescent chains
differ in precisely one intermediate partition. This is the published chain
description of RNNI, and identifies the actual shared equal-time facet. -/
def ChamberAdj {N : ℕ} (i : Slot N) (c d : RankedChamber N) : Prop :=
  c.chain ≠ d.chain ∧ ∀ k : Fin (N+1), k.val ≠ i.1+1 → c.chain k = d.chain k

end

end TimeTreeLimit

/- Source module: TimeTreeLimit.Norms -/
namespace TimeTreeLimit
noncomputable section

theorem l1_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l1 u v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem l1_self {N : ℕ} (u : Clock N) : l1 u u = 0 := by simp [l1]

theorem l1_symm {N : ℕ} (u v : Clock N) : l1 u v = l1 v u := by
  unfold l1
  apply Finset.sum_congr rfl
  intro i hi
  exact abs_sub_comm _ _

theorem l1_triangle {N : ℕ} (u v w : Clock N) :
    l1 u w ≤ l1 u v + l1 v w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_sub_le (u i) (v i) (w i))

theorem l1_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u v : Clock N) :
    l1 (fun i => a*u i) (fun i => a*v i) = a*l1 u v := by
  simp only [l1,← mul_sub,abs_mul,abs_of_nonneg ha,Finset.mul_sum]

theorem l1_translate {N : ℕ} (b : ℝ) (u v : Clock N) :
    l1 (fun i => u i+b) (fun i => v i+b) = l1 u v := by simp [l1]

theorem l2_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l2 u v := Real.sqrt_nonneg _

theorem l2_self {N : ℕ} (u : Clock N) : l2 u u = 0 := by simp [l2]

theorem l2_symm {N : ℕ} (u v : Clock N) : l2 u v = l2 v u := by
  unfold l2
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem l2_sq {N : ℕ} (u v : Clock N) :
    (l2 u v)^2 = ∑ i, (u i-v i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem l2_le_l1 {N : ℕ} (u v : Clock N) : l2 u v ≤ l1 u v := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : Fin N => |u i-v i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  have hs := l2_sq u v
  have hn := l1_nonneg u v
  have hp := l2_nonneg u v
  change (∑ i, (u i-v i)^2) ≤ (l1 u v)^2 at h
  nlinarith

theorem l1_le_sqrt_mul_l2 {N : ℕ} (u v : Clock N) :
    l1 u v ≤ Real.sqrt N * l2 u v := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin N => |u i-v i|) (fun _ : Fin N => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at hc
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hn
  have hs := l2_sq u v
  have hprod : (Real.sqrt N * l2 u v)^2 = (N:ℝ)*∑ i, (u i-v i)^2 := by
    rw [mul_pow,hr,hs]
  have hp := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (l2_nonneg u v)
  have hl := l1_nonneg u v
  change (l1 u v)^2 ≤ (∑ i, (u i-v i)^2)*(N:ℝ) at hc
  nlinarith

theorem l2_triangle {N : ℕ} (u v w : Clock N) :
    l2 u w ≤ l2 u v + l2 v w := by
  let a : Clock N := fun i => u i-v i
  let b : Clock N := fun i => v i-w i
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hs1 := l2_sq u v
  have hs2 := l2_sq v w
  have hs3 := l2_sq u w
  have hp1 := l2_nonneg u v
  have hp2 := l2_nonneg v w
  have hp3 := l2_nonneg u w
  have inner : (∑ i, a i*b i) ≤ l2 u v*l2 v w := by
    have hprod : 0 ≤ l2 u v*l2 v w := mul_nonneg hp1 hp2
    have hsprod : (l2 u v*l2 v w)^2 =
        (∑ i, a i^2)*(∑ i, b i^2) := by
      rw [mul_pow,hs1,hs2]
    nlinarith
  have expand : (∑ i, (u i-w i)^2) =
      (∑ i, a i^2)+(∑ i, b i^2)+2*(∑ i, a i*b i) := by
    calc
      (∑ i, (u i-w i)^2) = ∑ i, (a i^2+b i^2+2*(a i*b i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [a,b]
        ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  change (l2 u v)^2 = ∑ i, a i^2 at hs1
  change (l2 v w)^2 = ∑ i, b i^2 at hs2
  nlinarith

/-- Both norm comparisons persist along every genuine chamber walk. -/
theorem walk_cost_comparison {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (w : Walk Adj x y) :
    walkCost l2 w ≤ walkCost l1 w ∧
      walkCost l1 w ≤ Real.sqrt N * walkCost l2 w := by
  induction w with
  | nil c u hu => simp [walkCost]
  | segment c u v hu hv tail ih =>
      have h0 := l2_le_l1 u v
      have h1 := l1_le_sqrt_mul_l2 u v
      simp only [walkCost]
      constructor <;> nlinarith [ih.1,ih.2]
  | facet c d i u hu tie edge tail ih => exact ih

theorem walk_cost_nonneg {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y}
    (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
    (w : Walk Adj x y) : 0 ≤ walkCost norm w := by
  induction w with
  | nil => simp [walkCost]
  | segment c u v hu hv tail ih => exact add_nonneg (hn u v) ih
  | facet c d i u hu tie edge tail ih => exact ih

/-- The ordered-time projection is nonexpanding for either chamber norm. -/
theorem walk_projection_lower {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ)
    (self : ∀ u, norm u u = 0)
    (triangle : ∀ u v w, norm u w ≤ norm u v+norm v w)
    {x y} (w : Walk Adj x y) : norm x.2 y.2 ≤ walkCost norm w := by
  induction w with
  | nil c u hu => simpa [walkCost] using le_of_eq (self u)
  | @segment c u v hu hv z tail ih =>
      exact le_trans (triangle u v z.2) (add_le_add le_rfl ih)
  | facet c d i u hu tie edge tail ih => exact ih

theorem translated_l1 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l1 u (fun i => u i+a) = (N:ℝ)*a := by
  simp [l1,abs_of_nonneg ha]

theorem translated_l2 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l2 u (fun i => u i+a) = Real.sqrt N*a := by
  have hs := l2_sq u (fun i => u i+a)
  simp only [sub_add_cancel_left,neg_sq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hr := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hp := l2_nonneg u (fun i => u i+a)
  have hprod := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) ha
  nlinarith

/-- A chamber is isometric for either norm: the globally defined ordered-time
projection excludes shorter detours through other topologies. -/
theorem distance_in_one_chamber {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u v : Clock N}
    (hu : Cone u) (hv : Cone v)
    (norm : Clock N → Clock N → ℝ)
    (nonneg : ∀ x y, 0 ≤ norm x y) (self : ∀ x, norm x x = 0)
    (triangle : ∀ x y z, norm x z ≤ norm x y+norm y z) :
    distance Adj norm (c,u) (c,v) = norm u v := by
  let direct : Walk Adj (c,u) (c,v) := .segment c u v hu hv (.nil c v hv)
  have hcost : walkCost norm direct = norm u v := by simp [direct,walkCost]
  apply le_antisymm
  · rw [← hcost]
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro r ⟨w,rfl⟩
      exact walk_cost_nonneg norm nonneg w
    · exact ⟨direct,rfl⟩
  · apply le_csInf
    · exact ⟨walkCost norm direct,⟨direct,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      exact walk_projection_lower norm self triangle w

theorem cone_translate {N : ℕ} {u : Clock N} (hu : Cone u)
    {a : ℝ} (ha : 0 ≤ a) : Cone (fun i => u i+a) := by
  exact ⟨fun i => add_nonneg (hu.1 i) ha,fun i j hij => add_le_add (hu.2 hij) le_rfl⟩

/-- The dimension factor sqrt(N) is attained within every ranked chamber. -/
theorem sharp_dimension_example {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u : Clock N} (hu : Cone u) :
    distance Adj l1 (c,u) (c,fun i => u i+1) = (N:ℝ) ∧
    distance Adj l2 (c,u) (c,fun i => u i+1) = Real.sqrt N := by
  have hv := cone_translate hu (show (0:ℝ) ≤ 1 by norm_num)
  constructor
  · rw [distance_in_one_chamber c hu hv l1 l1_nonneg l1_self l1_triangle,
      translated_l1 (by norm_num)]
    ring
  · rw [distance_in_one_chamber c hu hv l2 l2_nonneg l2_self l2_triangle,
      translated_l2 (by norm_num)]
    ring

theorem distance_norm_comparison {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × Clock N}
    (paths : Nonempty (Walk Adj x y)) :
    distance Adj l2 x y ≤ distance Adj l1 x y ∧
      distance Adj l1 x y ≤ Real.sqrt N * distance Adj l2 x y := by
  have nonempty (norm : Clock N → Clock N → ℝ) :
      {r | ∃ w : Walk Adj x y, walkCost norm w = r}.Nonempty := by
    rcases paths with ⟨w⟩
    exact ⟨walkCost norm w,⟨w,rfl⟩⟩
  have bdd (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v) :
      BddBelow {r | ∃ w : Walk Adj x y, walkCost norm w = r} := by
    refine ⟨0,?_⟩
    rintro r ⟨w,rfl⟩
    exact walk_cost_nonneg norm hn w
  have lewalk (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
      (w : Walk Adj x y) : distance Adj norm x y ≤ walkCost norm w :=
    csInf_le (bdd norm hn) ⟨w,rfl⟩
  constructor
  · apply le_csInf (nonempty l1)
    rintro r ⟨w,rfl⟩
    exact le_trans (lewalk l2 l2_nonneg w) (walk_cost_comparison w).1
  · have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hdiv : distance Adj l1 x y / Real.sqrt N ≤ distance Adj l2 x y := by
      apply le_csInf (nonempty l2)
      rintro r ⟨w,rfl⟩
      apply (div_le_iff₀ hs).mpr
      have h0 := lewalk l1 l1_nonneg w
      have h1 := (walk_cost_comparison w).2
      nlinarith
    have h := (div_le_iff₀ hs).mp hdiv
    nlinarith

theorem root_raise_cone {N : ℕ} {u : Clock (N+1)} (hu : Cone u) :
    Cone (Function.update u (Fin.last N) (u (Fin.last N)+1)) := by
  constructor
  · intro i
    by_cases hi : i = Fin.last N
    · simp only [Function.update_apply,hi,if_pos]
      linarith [hu.1 (Fin.last N)]
    · simpa [Function.update_apply,hi] using hu.1 i
  · intro i j hij
    by_cases hi : i = Fin.last N
    · have hj : j = Fin.last N := by
        rw [hi] at hij
        exact le_antisymm (Fin.le_last j) hij
      simp [hi,hj]
    · by_cases hj : j = Fin.last N
      · have h := hu.2 (show i ≤ Fin.last N by exact Fin.le_last i)
        simp only [Function.update_apply,hi,if_false,hj,if_pos]
        linarith
      · simpa [Function.update_apply,hi,hj] using hu.2 hij

theorem root_raise_l1 {N : ℕ} (u : Clock (N+1)) :
    l1 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  calc
    _ = ∑ i : Fin (N+1), if i = Fin.last N then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = Fin.last N <;> simp [Function.update_apply,h]
    _ = 1 := by simp

theorem root_raise_l2 {N : ℕ} (u : Clock (N+1)) :
    l2 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  have hs : (∑ i : Fin (N+1),
      (u i-Function.update u (Fin.last N) (u (Fin.last N)+1) i)^2) = 1 := by
    calc
      _ = ∑ i : Fin (N+1), if i = Fin.last N then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i = Fin.last N <;> simp [Function.update_apply,h]
      _ = 1 := by simp
  have h := l2_sq u (Function.update u (Fin.last N) (u (Fin.last N)+1))
  rw [hs] at h
  nlinarith [l2_nonneg u (Function.update u (Fin.last N) (u (Fin.last N)+1))]

theorem sharp_single_coordinate {N : ℕ} {C : Type*}
    {Adj : Slot (N+1) → C → C → Prop} (c : C) {u : Clock (N+1)} (hu : Cone u) :
    distance Adj l1 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 ∧
    distance Adj l2 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  constructor
  · rw [distance_in_one_chamber c hu (root_raise_cone hu) l1 l1_nonneg l1_self l1_triangle]
    exact root_raise_l1 u
  · rw [distance_in_one_chamber c hu (root_raise_cone hu) l2 l2_nonneg l2_self l2_triangle]
    exact root_raise_l2 u

/-- In every dimension at least two, the two intrinsic metrics admit no
single scalar conversion, already on one chamber. -/
theorem no_scalar_conversion (N : ℕ) {C : Type*}
    {Adj : Slot (N+2) → C → C → Prop} (c : C) :
    ¬ ∃ a : ℝ, ∀ u v : Clock (N+2), Cone u → Cone v →
      a*distance Adj l1 (c,u) (c,v) = distance Adj l2 (c,u) (c,v) := by
  rintro ⟨a,h⟩
  let u : Clock (N+2) := fun _ => 0
  have hu : Cone u := ⟨by intro i; simp [u],by intro i j hij; simp [u]⟩
  have hs := sharp_single_coordinate (Adj := Adj) c hu
  have he := h u _ hu (root_raise_cone hu)
  rw [hs.1,hs.2] at he
  have ha : a = 1 := by linarith
  have ht := sharp_dimension_example (Adj := Adj) c hu
  have he' := h u (fun i => u i+1) hu (cone_translate hu (by norm_num))
  rw [ht.1,ht.2,ha,one_mul] at he'
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ N+2 by positivity)
  have hn : (0:ℝ) ≤ N := by positivity
  norm_num only [Nat.cast_add,Nat.cast_ofNat] at he'
  nlinarith

end

end TimeTreeLimit

/- Source module: TimeTreeLimit.Walks -/
/-! The finite chamber-walk transfer.  Its hypotheses contain only ordinary
integer-grid shortestness and a real limit, not the desired continuous metric
identification.  Metric.lean proves that limit for the clock program. -/
namespace TimeTreeLimit

noncomputable section

theorem quantize_valid {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : IValid (quantize δ u) := by
  constructor
  · intro i
    have hf : 0 ≤ Int.floor (u i / δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hu.1 i) (le_of_lt hδ))
    dsimp [quantize]
    omega
  · intro i j hij
    have hf := Int.floor_mono (div_le_div_of_nonneg_right (hu.2 hij) (le_of_lt hδ))
    dsimp [quantize]
    omega

theorem slack_cone {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {u : IClock N} (hu : IValid u) : Cone (slack δ u) := by
  constructor
  · intro i
    have hr : (i.val : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast hu.1 i
    exact mul_nonneg hδ (by linarith)
  · intro i j hij
    have hr : (u i : ℝ) + (j.val : ℝ) - (i.val : ℝ) ≤ (u j : ℝ) := by
      exact_mod_cast hu.2 i j hij
    exact mul_le_mul_of_nonneg_left (by linarith) hδ

theorem quantize_facet {N : ℕ} {δ : ℝ} {u : Clock N} (i : Slot N)
    (htie : u i.lo = u i.hi) :
    quantize δ u i.hi = quantize δ u i.lo + 1 := by
  simp only [quantize, ← htie]
  simp only [Slot.hi, Slot.lo, Nat.cast_add, Nat.cast_one]
  ring

theorem slack_facet {N : ℕ} (δ : ℝ) {u : IClock N} (i : Slot N)
    (hunit : u i.hi = u i.lo + 1) : slack δ u i.lo = slack δ u i.hi := by
  have hr : (u i.hi : ℝ) = (u i.lo : ℝ) + 1 := by exact_mod_cast hunit
  unfold slack
  rw [hr]
  simp only [Slot.lo, Slot.hi, Nat.cast_add, Nat.cast_one]
  ring

theorem l1_slack {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u v : IClock N) :
    l1 (slack δ u) (slack δ v) = δ * il1 u v := by
  unfold l1 il1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : slack δ u i - slack δ v i = δ * ((u i : ℝ) - (v i : ℝ)) := by
    unfold slack
    ring
  rw [h, abs_mul, abs_of_nonneg hδ]

theorem roundedSlack_formula {N : ℕ} (δ : ℝ) (u : Clock N) (i : Fin N) :
    roundedSlack δ u i = δ * ((Int.floor (u i / δ) : ℝ) + 1) := by
  simp only [roundedSlack, slack, quantize, Int.cast_add, Int.cast_natCast,
    Int.cast_one]
  ring

theorem roundedSlack_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |roundedSlack δ u i - u i| ≤ δ := by
  have hf := Int.floor_le (u i / δ)
  have hc := Int.lt_floor_add_one (u i / δ)
  have hlo : (Int.floor (u i / δ) : ℝ) * δ ≤ u i := (le_div_iff₀ hδ).mp hf
  have hhi : u i < ((Int.floor (u i / δ) : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp hc
  rw [roundedSlack_formula]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem roundedSlack_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (roundedSlack δ u) ≤ (N : ℝ) * δ := by
  calc
    _ ≤ ∑ _i : Fin N, δ := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [abs_sub_comm] using roundedSlack_error hδ u i
    _ = _ := by simp

theorem roundedSlack_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (roundedSlack δ u) :=
  slack_cone (le_of_lt hδ) (quantize_valid hδ hu)

theorem quantize_segment_bound {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u v : Clock N) :
    δ * il1 (quantize δ u) (quantize δ v) ≤ l1 u v + 2 * (N : ℝ) * δ := by
  rw [← l1_slack (le_of_lt hδ)]
  change l1 (roundedSlack δ u) (roundedSlack δ v) ≤ _
  have h1 := l1_triangle (roundedSlack δ u) u (roundedSlack δ v)
  have h2 := l1_triangle u v (roundedSlack δ v)
  have h3 := roundedSlack_l1_error hδ u
  have h4 := roundedSlack_l1_error hδ v
  rw [l1_symm (roundedSlack δ u) u] at h1
  linarith

def liftWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × Clock N} (δ : ℝ) (hδ : 0 < δ) :
    Walk Adj x y → GridWalk Adj (x.1, quantize δ x.2) (y.1, quantize δ y.2)
  | .nil c u hu => .nil c (quantize δ u) (quantize_valid hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (quantize δ u) (quantize δ v) (quantize_valid hδ hu)
        (quantize_valid hδ hv) (liftWalk δ hδ tail)
  | .facet c d i u hu tie edge tail =>
      .facet c d i (quantize δ u) (quantize_valid hδ hu) (quantize_facet i tie)
        edge (liftWalk δ hδ tail)

def projectGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y : C × IClock N} (δ : ℝ) (hδ : 0 ≤ δ) :
    GridWalk Adj x y → Walk Adj (x.1, slack δ x.2) (y.1, slack δ y.2)
  | .nil c u hu => .nil c (slack δ u) (slack_cone hδ hu)
  | .segment c u v hu hv tail =>
      .segment c (slack δ u) (slack δ v) (slack_cone hδ hu)
        (slack_cone hδ hv) (projectGridWalk δ hδ tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i (slack δ u) (slack_cone hδ hu) (slack_facet δ i unit)
        edge (projectGridWalk δ hδ tail)

def walkError {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : ℝ :=
  2 * (N : ℝ) * (walkSegments w : ℝ) + (walkFacets w : ℝ)

theorem walkError_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkError w := by unfold walkError; positivity

theorem liftWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 < δ)
    (w : Walk Adj x y) :
    δ * gridCost (liftWalk δ hδ w) ≤ walkCost l1 w + δ * walkError w := by
  induction w with
  | nil c u hu => simp [liftWalk, gridCost, walkCost, walkError, walkSegments, walkFacets]
  | @segment c u v hu hv z tail ih =>
      have h := quantize_segment_bound hδ u v
      simp only [liftWalk, gridCost, walkCost, walkError, walkSegments, walkFacets,
        Nat.cast_add, Nat.cast_one] at ih ⊢
      nlinarith
  | @facet c d i u hu tie edge z tail ih =>
      simp only [liftWalk, gridCost, walkCost, walkError, walkSegments, walkFacets,
        Nat.cast_add, Nat.cast_one] at ih ⊢
      nlinarith

theorem projectGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 ≤ δ)
    (w : GridWalk Adj x y) :
    walkCost l1 (projectGridWalk δ hδ w) ≤ δ * gridCost w := by
  induction w with
  | nil c u hu => simp [projectGridWalk, gridCost, walkCost]
  | @segment c u v hu hv z tail ih =>
      simp only [projectGridWalk, gridCost, walkCost, l1_slack hδ]
      nlinarith
  | @facet c d i u hu unit edge z tail ih =>
      simp only [projectGridWalk, gridCost, walkCost]
      nlinarith

def appendWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y z} : Walk Adj x y → Walk Adj y z → Walk Adj x z
  | .nil _ _ _, q => q
  | .segment c u v hu hv tail, q => .segment c u v hu hv (appendWalk tail q)
  | .facet c d i u hu tie edge tail, q => .facet c d i u hu tie edge (appendWalk tail q)

theorem appendWalk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y z} (p : Walk Adj x y) (q : Walk Adj y z) :
    walkCost norm (appendWalk p q) = walkCost norm p + walkCost norm q := by
  induction p with
  | nil c u hu => simp [appendWalk, walkCost]
  | @segment c u v hu hv z tail ih => simp [appendWalk, walkCost, ih, add_assoc]
  | @facet c d i u hu tie edge z tail ih => simp [appendWalk, walkCost, ih]

def closeGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v : Clock N} (hu : Cone u) (hv : Cone v) (δ : ℝ) (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    Walk Adj (c,u) (d,v) :=
  .segment c u (roundedSlack δ u) hu (roundedSlack_cone hδ hu)
    (appendWalk (projectGridWalk δ (le_of_lt hδ) q)
      (.segment d (roundedSlack δ v) v (roundedSlack_cone hδ hv) hv (.nil d v hv)))

theorem closeGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ)
    (q : GridWalk Adj (c, quantize δ u) (d, quantize δ v)) :
    walkCost l1 (closeGridWalk hu hv δ hδ q) ≤ δ * gridCost q + 2 * (N : ℝ) * δ := by
  have hq := projectGridWalk_cost_bound (le_of_lt hδ) q
  have hu' := roundedSlack_l1_error hδ u
  have hv' := roundedSlack_l1_error hδ v
  simp only [closeGridWalk, walkCost]
  unfold roundedSlack at hu' hv' ⊢
  rw [appendWalk_cost]
  simp only [walkCost, add_zero]
  rw [l1_symm (slack δ (quantize δ v)) v]
  change walkCost l1 (projectGridWalk δ (le_of_lt hδ) q) ≤ _ at hq
  linarith

theorem walkCost_l1_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkCost l1 w := by
  induction w with
  | nil c u hu => simp [walkCost]
  | @segment c u v hu hv z tail ih => exact add_nonneg (l1_nonneg u v) ih
  | @facet c d i u hu tie edge z tail ih => exact ih

theorem distance_l1_le_walk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : distance Adj l1 x y ≤ walkCost l1 w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact walkCost_l1_nonneg p
  · exact ⟨w, rfl⟩

def adjustWalkEndpoints {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (w : Walk Adj (c,u') (d,v')) : Walk Adj (c,u) (d,v) :=
  .segment c u u' hu hu'
    (appendWalk w (.segment d v' v hv' hv (.nil d v hv)))

theorem distance_l1_endpoint_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u') (d,v'))) :
    distance Adj l1 (c,u) (d,v) ≤
      distance Adj l1 (c,u') (d,v') + l1 u u' + l1 v v' := by
  have hb : distance Adj l1 (c,u) (d,v) - l1 u u' - l1 v v' ≤
      distance Adj l1 (c,u') (d,v') := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w, ⟨w, rfl⟩⟩
    · rintro r ⟨w, rfl⟩
      have h := distance_l1_le_walk (adjustWalkEndpoints hu hv hu' hv' w)
      simp only [adjustWalkEndpoints, walkCost, appendWalk_cost, add_zero] at h
      rw [l1_symm v' v] at h
      linarith
  linarith

/-- Endpoint perturbations stay in their respective chambers. No assumption
about the minimizing itinerary, or symmetry of the chamber relation, is used. -/
theorem distance_l1_endpoints_lipschitz {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u) (d,v)))
    (paths' : Nonempty (Walk Adj (c,u') (d,v'))) :
    |distance Adj l1 (c,u) (d,v) - distance Adj l1 (c,u') (d,v')| ≤
      l1 u u' + l1 v v' := by
  have h1 := distance_l1_endpoint_bound hu hv hu' hv' paths'
  have h2 := distance_l1_endpoint_bound hu' hv' hu hv paths
  rw [l1_symm u' u, l1_symm v' v] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact original integer-grid shortestness, stated with a realized path. -/
def GridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : GridWalk Adj x y, gridCost q = D) ∧
    ∀ q : GridWalk Adj x y, D ≤ gridCost q

theorem le_of_scaled_small_errors {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) : a ≤ b := by
  by_contra hn
  have hab : 0 < a - b := by linarith
  have hp : 0 < K + 1 := by linarith
  let ε := (a - b) / (K + 1)
  have he : 0 < ε := div_pos hab hp
  have heq : ε * (K + 1) = a - b := div_mul_cancel₀ _ (ne_of_gt hp)
  have hh := h ε he
  nlinarith

/-- A concrete grid approximation identifies the intrinsic L1 metric.
The limit hypothesis is proved for FindPath's fixed clock program in Metric.lean. -/
theorem distance_eq_grid_limit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) (D : ℝ → ℝ) (L : ℝ)
    (shortest : ∀ δ : ℝ, 0 < δ →
      GridMinimum Adj (c,quantize δ u) (d,quantize δ v) (D δ))
    (limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ * D δ - L| ≤ ε) :
    distance Adj l1 (c,u) (d,v) = L := by
  have lower : ∀ w : Walk Adj (c,u) (d,v), L ≤ walkCost l1 w := by
    intro w
    apply le_of_scaled_small_errors (K := walkError w + 1) (by
      have h := walkError_nonneg w
      linarith)
    intro ε hε
    rcases limit ε hε with ⟨δ, hδ, hδε, herr⟩
    have hg := mul_le_mul_of_nonneg_left ((shortest δ hδ).2 (liftWalk δ hδ w))
      (le_of_lt hδ)
    have hl := liftWalk_cost_bound hδ w
    have he := mul_le_mul_of_nonneg_right hδε (walkError_nonneg w)
    have ha := (abs_le.mp herr).1
    nlinarith
  have upper : distance Adj l1 (c,u) (d,v) ≤ L := by
    apply le_of_scaled_small_errors (K := 2 * (N : ℝ) + 1) (by positivity)
    intro ε hε
    rcases limit ε hε with ⟨δ, hδ, hδε, herr⟩
    rcases (shortest δ hδ).1 with ⟨q, hq⟩
    have hw := distance_l1_le_walk (closeGridWalk hu hv δ hδ q)
    have hc := closeGridWalk_cost_bound hu hv hδ q
    rw [hq] at hc
    have he := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 2 * (N : ℝ) by positivity)
    have ha := (abs_le.mp herr).2
    nlinarith
  apply le_antisymm upper
  apply le_csInf
  · rcases (shortest 1 (by norm_num)).1 with ⟨q, hq⟩
    exact ⟨walkCost l1 (closeGridWalk hu hv 1 (by norm_num) q),
      ⟨closeGridWalk hu hv 1 (by norm_num) q, rfl⟩⟩
  · rintro r ⟨w, rfl⟩
    exact lower w

end

end TimeTreeLimit

/- Source module: CaterpillarDistance.Chain -/
/-! Nested prefix clades encode ranked caterpillars without orienting their
bottom cherry.  Attachment profiles and equal-time facets are concrete. -/

noncomputable section
open scoped BigOperators

namespace CaterpillarDistance

def prefixClade {n : ℕ} (o : FineOrder n) (j : Fin (n + 1)) :
    Finset (Fin (n + 2)) :=
  Finset.univ.filter (fun a => (o.symm a).val ≤ j.val + 1)

structure CatChamber (n : ℕ) where
  clades : Fin (n + 1) → Finset (Fin (n + 2))
  realizes : ∃ o : FineOrder n, ∀ j, clades j = prefixClade o j

def catOfOrder {n : ℕ} (o : FineOrder n) : CatChamber n :=
  ⟨prefixClade o, o, fun _ => rfl⟩

theorem cat_ext {n : ℕ} {c d : CatChamber n} (h : c.clades = d.clades) : c = d := by
  cases c
  cases d
  cases h
  rfl

def chosenOrder {n : ℕ} (c : CatChamber n) : FineOrder n :=
  Classical.choose c.realizes

theorem chosenOrder_realizes {n : ℕ} (c : CatChamber n) (j : Fin (n + 1)) :
    c.clades j = prefixClade (chosenOrder c) j :=
  Classical.choose_spec c.realizes j

def parentSlot {n : ℕ} (p : Fin (n + 2)) : Fin (n + 1) :=
  ⟨p.val - 1, by have := p.isLt; omega⟩

theorem parentSlot_zero {n : ℕ} : parentSlot (0 : Fin (n + 2)) = 0 := by
  apply Fin.ext
  rfl

theorem parentSlot_succ {n : ℕ} (i : Fin (n + 1)) : parentSlot i.succ = i := by
  apply Fin.ext
  simp [parentSlot]

theorem parentSlot_monotone {n : ℕ} : Monotone (parentSlot (n := n)) := by
  intro i j hij
  change i.val - 1 ≤ j.val - 1
  exact Nat.sub_le_sub_right hij 1

def catParent {n : ℕ} (c : CatChamber n) (a : Fin (n + 2)) : Fin (n + 1) :=
  parentSlot ((chosenOrder c).symm a)

theorem mem_prefix_iff {n : ℕ} (o : FineOrder n)
    (a : Fin (n + 2)) (j : Fin (n + 1)) :
    a ∈ prefixClade o j ↔ parentSlot (o.symm a) ≤ j := by
  simp only [prefixClade, Finset.mem_filter, Finset.mem_univ, true_and]
  change (o.symm a).val ≤ j.val + 1 ↔ (o.symm a).val - 1 ≤ j.val
  omega

theorem mem_clade_iff {n : ℕ} (c : CatChamber n)
    (a : Fin (n + 2)) (j : Fin (n + 1)) :
    a ∈ c.clades j ↔ catParent c a ≤ j := by
  rw [chosenOrder_realizes, mem_prefix_iff]
  rfl

/-- The attachment slot is independent of the chosen ordering of the bottom cherry. -/
theorem catParent_realizer {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j) (a : Fin (n + 2)) :
    catParent c a = parentSlot (o.symm a) := by
  have hiff : ∀ j, catParent c a ≤ j ↔ parentSlot (o.symm a) ≤ j := by
    intro j
    rw [← mem_clade_iff, ho, mem_prefix_iff]
  apply le_antisymm
  · exact (hiff _).mpr le_rfl
  · exact (hiff _).mp le_rfl

theorem catParent_of_order {n : ℕ} (o : FineOrder n) (a : Fin (n + 2)) :
    catParent (catOfOrder o) a = parentSlot (o.symm a) :=
  catParent_realizer _ o (fun _ => rfl) a

def catProfile {n : ℕ} (c : CatChamber n) (u : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) : Profile (Fin (n + 2)) where
  height a := u (catParent c a)
  base := u 0
  nonnegative := hu.1 0
  lower a := hu.2 (Fin.zero_le _)
  cherry := by
    refine ⟨chosenOrder c 0, chosenOrder c (0 : Fin (n + 1)).succ,
      fine_order_cherry_distinct _, ?_, ?_⟩
    · simp [catParent, parentSlot]
    · simp [catParent, parentSlot]

theorem catProfile_inFine {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j)
    (u : TimeTreeLimit.Clock (n + 1)) (hu : TimeTreeLimit.Cone u) :
    InFine o (catProfile c u hu) := by
  intro i j hij
  change u (catParent c (o i)) ≤ u (catParent c (o j))
  rw [catParent_realizer c o ho, catParent_realizer c o ho,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hu.2 (parentSlot_monotone hij)

theorem catProfile_clocks {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j)
    (u : TimeTreeLimit.Clock (n + 1)) (hu : TimeTreeLimit.Cone u) :
    fineClocks o (catProfile c u hu) = u := by
  funext i
  change u (catParent c (o i.succ)) = u i
  rw [catParent_realizer c o ho, Equiv.symm_apply_apply, parentSlot_succ]

theorem fineClocks_cone {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (ho : InFine o h) :
    TimeTreeLimit.Cone (fineClocks o h) := by
  constructor
  · intro i
    exact h.nonnegative.trans (h.lower _)
  · intro i j hij
    apply ho
    change i.val + 1 ≤ j.val + 1
    exact Nat.add_le_add_right hij 1

theorem profile_from_fine {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (ho : InFine o h) :
    catProfile (catOfOrder o) (fineClocks o h) (fineClocks_cone o h ho) = h := by
  apply profile_ext
  funext a
  change fineClocks o h (catParent (catOfOrder o) a) = h.height a
  rw [catParent_of_order]
  let p := o.symm a
  have ha : o p = a := o.apply_symm_apply a
  by_cases hp : p = 0
  · have ha0 : a = o 0 := by simpa [hp] using ha.symm
    rw [ha0]
    simp only [Equiv.symm_apply_apply, parentSlot_zero, fineClocks]
    rw [fine_second_minimum ho, fine_first_minimum ho]
  · have hps : (parentSlot p).succ = p := by
      apply Fin.ext
      have hpv : p.val ≠ 0 := fun h => hp (Fin.ext h)
      change (p.val - 1) + 1 = p.val
      omega
    change h.height (o (parentSlot p).succ) = h.height a
    rw [hps, ha]

def CatAdj {n : ℕ} (i : TimeTreeLimit.Slot (n + 1)) (c d : CatChamber n) : Prop :=
  c.clades ≠ d.clades ∧ ∀ j : Fin (n + 1), j ≠ i.lo → c.clades j = d.clades j

theorem equal_clock_of_cut_membership {n : ℕ}
    (i : TimeTreeLimit.Slot (n + 1)) (u : TimeTreeLimit.Clock (n + 1))
    (htie : u i.lo = u i.hi) (r s : Fin (n + 1))
    (hcuts : ∀ j, j ≠ i.lo → (r ≤ j ↔ s ≤ j)) : u r = u s := by
  have hilo : i.hi ≠ i.lo := by
    intro h
    have hv := congrArg Fin.val h
    simp only [TimeTreeLimit.Slot.hi, TimeTreeLimit.Slot.lo] at hv
    omega
  have lohi : i.lo ≤ i.hi := by
    change i.val ≤ i.val + 1
    omega
  have forward : ∀ r s : Fin (n + 1), r < s →
      (∀ j, j ≠ i.lo → (r ≤ j ↔ s ≤ j)) → u r = u s := by
    intro r s hrs hrel
    have hr : r = i.lo := by
      by_contra hne
      exact (not_le_of_gt hrs) ((hrel r hne).mp le_rfl)
    have hsle : s ≤ i.hi := (hrel i.hi hilo).mp (by simpa [hr] using lohi)
    have hs : s = i.hi := by
      apply Fin.ext
      rw [hr] at hrs
      have h1 : i.val < s.val := hrs
      have h2 : s.val ≤ i.val + 1 := hsle
      change s.val = i.val + 1
      omega
    rw [hr, hs, htie]
  rcases lt_trichotomy r s with hrs | hrs | hsr
  · exact forward r s hrs hcuts
  · rw [hrs]
  · exact (forward s r hsr (fun j hj => (hcuts j hj).symm)).symm

/-- A genuine consecutive-prefix change at a tied pair changes no leaf attachment. -/
theorem cat_facet_profile {n : ℕ} (i : TimeTreeLimit.Slot (n + 1))
    (c d : CatChamber n) (u : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) (htie : u i.lo = u i.hi) (hadj : CatAdj i c d) :
    catProfile c u hu = catProfile d u hu := by
  apply profile_ext
  funext a
  apply equal_clock_of_cut_membership i u htie
  intro j hj
  rw [← mem_clade_iff, ← mem_clade_iff, hadj.2 j hj]

theorem cat_segment_cost {n : ℕ} (c : CatChamber n)
    (u v : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v) :
    fineCost (chosenOrder c) (catProfile c u hu) (catProfile c v hv) =
      TimeTreeLimit.l1 u v := by
  unfold fineCost
  rw [catProfile_clocks c (chosenOrder c) (chosenOrder_realizes c),
    catProfile_clocks c (chosenOrder c) (chosenOrder_realizes c)]
  rfl

/-- All weakly ordered representatives of one profile have the same clocks. -/
theorem equal_profile_sorted_clocks {n : ℕ} (h : Profile (Fin (n + 2)))
    (o p : FineOrder n) (ho : InFine o h) (hp : InFine p h) :
    fineClocks o h = fineClocks p h := by
  have heq := Tuple.unique_monotone ho hp
  funext i
  exact congrFun heq i.succ

/-- An adjacent leaf transposition changes only its intervening prefix. -/
theorem adjacent_prefix_unchanged {n : ℕ} (o : FineOrder n)
    (r : Fin (n + 1)) (j : Fin (n + 1)) (hne : r.val ≠ j.val + 1) :
    prefixClade (swapFineOrder o r.castSucc r.succ) j = prefixClade o j := by
  apply Finset.ext
  intro a
  simp only [prefixClade, Finset.mem_filter, Finset.mem_univ, true_and]
  change (Equiv.swap r.castSucc r.succ (o.symm a)).val ≤ j.val + 1 ↔
    (o.symm a).val ≤ j.val + 1
  by_cases hl : o.symm a = r.castSucc
  · rw [hl, Equiv.swap_apply_left]
    change r.val + 1 ≤ j.val + 1 ↔ r.val ≤ j.val + 1
    omega
  · by_cases hr : o.symm a = r.succ
    · rw [hr, Equiv.swap_apply_right]
      change r.val ≤ j.val + 1 ↔ r.val + 1 ≤ j.val + 1
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hl hr]

/-- Swapping the first two leaves is the same ranked tree, not a metric edge. -/
theorem cat_bottom_swap {n : ℕ} (o : FineOrder n) :
    catOfOrder (swapFineOrder o 0 (0 : Fin (n + 1)).succ) = catOfOrder o := by
  apply cat_ext
  funext j
  exact adjacent_prefix_unchanged o (0 : Fin (n + 1)) j (by simp)

def rankSwapSlot {n : ℕ} (r : Fin (n + 1)) (hr : 0 < r.val) :
    TimeTreeLimit.Slot (n + 1) :=
  ⟨r.val - 1, by have := r.isLt; omega⟩

/-- Every remaining adjacent leaf swap is exactly one ranked-caterpillar NNI. -/
theorem cat_adjacent_swap {n : ℕ} (o : FineOrder n)
    (r : Fin (n + 1)) (hr : 0 < r.val) :
    CatAdj (rankSwapSlot r hr) (catOfOrder o)
      (catOfOrder (swapFineOrder o r.castSucc r.succ)) := by
  constructor
  · intro heq
    let j := (rankSwapSlot r hr).lo
    have hm : o r.castSucc ∈ prefixClade o j := by
      rw [mem_prefix_iff, Equiv.symm_apply_apply]
      change r.val - 1 ≤ r.val - 1
      exact le_rfl
    have hn : o r.castSucc ∉ prefixClade (swapFineOrder o r.castSucc r.succ) j := by
      simp only [prefixClade, Finset.mem_filter, Finset.mem_univ, true_and]
      change ¬ (Equiv.swap r.castSucc r.succ (o.symm (o r.castSucc))).val ≤
        (r.val - 1) + 1
      rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]
      change ¬ r.val + 1 ≤ (r.val - 1) + 1
      omega
    have hj := congrFun heq j
    change prefixClade o j = prefixClade (swapFineOrder o r.castSucc r.succ) j at hj
    rw [hj] at hm
    exact hn hm
  · intro j hj
    have hne : r.val ≠ j.val + 1 := by
      intro heq
      apply hj
      apply Fin.ext
      change j.val = r.val - 1
      omega
    exact (adjacent_prefix_unchanged o r j hne).symm

theorem adjacent_tie_clock {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (r : Fin (n + 1)) (hr : 0 < r.val)
    (htie : h.height (o r.castSucc) = h.height (o r.succ)) :
    fineClocks o h (rankSwapSlot r hr).lo =
      fineClocks o h (rankSwapSlot r hr).hi := by
  have hlo : ((rankSwapSlot r hr).lo).succ = r.castSucc := by
    apply Fin.ext
    change (r.val - 1) + 1 = r.val
    omega
  have hhi : ((rankSwapSlot r hr).hi).succ = r.succ := by
    apply Fin.ext
    change ((r.val - 1) + 1) + 1 = r.val + 1
    omega
  simpa only [fineClocks, hlo, hhi] using htie

end CaterpillarDistance

end

/- Source module: CaterpillarDistance.Gallery -/
/-! All sorted refinements of one physical caterpillar profile are joined by
actual adjacent equal-time facets.  A lexicographic descent sorts the current
order by its positions in the target order.  Every inversion has equal physical
height because both leaf orders are weakly increasing. -/

noncomputable section

namespace CaterpillarDistance

theorem fine_eq_of_relative_monotone {n : ℕ} (o p : FineOrder n)
    (hmono : Monotone (p.symm ∘ o)) : o = p := by
  have heq := Tuple.unique_monotone (f := fun i : Fin (n + 2) => i)
    (σ := o.trans p.symm) (τ := Equiv.refl _) hmono monotone_id
  apply Equiv.ext
  intro i
  apply p.symm.injective
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply] using congrFun heq i

/-- One tied adjacent leaf swap has zero cost; at the bottom it is the very
same unoriented cherry, and elsewhere it is one concrete ranked NNI facet. -/
theorem zero_adjacent_tie {n : ℕ} (h : Profile (Fin (n + 2)))
    (o : FineOrder n) (ho : InFine o h) (r : Fin (n + 1))
    (htie : h.height (o r.castSucc) = h.height (o r.succ)) :
    ∃ w : TimeTreeLimit.Walk CatAdj
      (catOfOrder o, fineClocks o h)
      (catOfOrder (swapFineOrder o r.castSucc r.succ),
        fineClocks (swapFineOrder o r.castSucc r.succ) h),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
  have hs := equal_height_swap_inFine o h r.castSucc r.succ ho htie
  have hc := equal_profile_sorted_clocks h o
    (swapFineOrder o r.castSucc r.succ) ho hs
  rw [← hc]
  have hu := fineClocks_cone o h ho
  by_cases hr : r = 0
  · subst r
    have hbottom : catOfOrder (swapFineOrder o (0 : Fin (n + 1)).castSucc
        (0 : Fin (n + 1)).succ) = catOfOrder o := cat_bottom_swap o
    rw [hbottom]
    exact ⟨.nil (catOfOrder o) (fineClocks o h) hu, rfl⟩
  · have hpos : 0 < r.val := by
      have hne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
      omega
    exact ⟨.facet (catOfOrder o)
      (catOfOrder (swapFineOrder o r.castSucc r.succ))
      (rankSwapSlot r hpos) (fineClocks o h) hu
      (adjacent_tie_clock o h r hpos htie) (cat_adjacent_swap o r hpos)
      (.nil _ _ hu), rfl⟩

/-- The fiber of a physical profile is connected by a finite zero-cost gallery
of actual adjacent ranked-caterpillar NNI facets.  No gallery-connectivity
assumption is used. -/
theorem zero_tie_gallery {n : ℕ} (h : Profile (Fin (n + 2)))
    (o p : FineOrder n) (ho : InFine o h) (hp : InFine p h) :
    ∃ w : TimeTreeLimit.Walk CatAdj
      (catOfOrder o, fineClocks o h) (catOfOrder p, fineClocks p h),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
  classical
  let rank : FineOrder n → Lex (Fin (n + 2) → Fin (n + 2)) :=
    fun q => toLex (p.symm ∘ q)
  letI : Preorder (FineOrder n) := Preorder.lift rank
  have wf : WellFounded ((· < ·) : FineOrder n → FineOrder n → Prop) :=
    inferInstance
  have allOrders : ∀ q : FineOrder n, InFine q h →
      ∃ w : TimeTreeLimit.Walk CatAdj
        (catOfOrder q, fineClocks q h) (catOfOrder p, fineClocks p h),
        TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
    intro q
    refine wf.induction (C := fun q => InFine q h →
      ∃ w : TimeTreeLimit.Walk CatAdj
        (catOfOrder q, fineClocks q h) (catOfOrder p, fineClocks p h),
        TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0) q ?_
    intro q ih hq
    by_cases hmono : Monotone (p.symm ∘ q)
    · have heq := fine_eq_of_relative_monotone q p hmono
      subst q
      exact ⟨.nil _ _ (fineClocks_cone p h hp), rfl⟩
    · have hbad : ∃ r : Fin (n + 1),
          p.symm (q r.succ) < p.symm (q r.castSucc) := by
        by_contra hn
        push_neg at hn
        apply hmono
        exact Fin.monotone_iff_le_succ.mpr hn
      obtain ⟨r, hr⟩ := hbad
      have hidx : r.castSucc ≤ r.succ := by
        change r.val ≤ r.val + 1
        omega
      have hheight : h.height (q r.castSucc) = h.height (q r.succ) := by
        apply le_antisymm (hq hidx)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hp hr.le
      have hs : InFine (swapFineOrder q r.castSucc r.succ) h :=
        equal_height_swap_inFine q h r.castSucc r.succ hq hheight
      have hless : swapFineOrder q r.castSucc r.succ < q := by
        change toLex (p.symm ∘ swapFineOrder q r.castSucc r.succ) <
          toLex (p.symm ∘ q)
        exact Pi.lex_desc (f := p.symm ∘ q) hidx hr
      obtain ⟨tail, htail⟩ := ih (swapFineOrder q r.castSucc r.succ) hless hs
      obtain ⟨first, hfirst⟩ := zero_adjacent_tie h q hq r hheight
      exact ⟨TimeTreeLimit.appendWalk first tail, by
        rw [TimeTreeLimit.appendWalk_cost, hfirst, htail, add_zero]⟩
  exact allOrders o ho

end CaterpillarDistance

end

/- Source module: TimeTreeLimit.IntegerPaths -/
/-! Exact unit expansion of a same-chamber integer Manhattan segment.
This closes the connection between GridWalk's compact segments and the
ordinary single-event-time moves in DCT. -/
namespace TimeTreeLimit

noncomputable section

def clockSteps {N : ℕ} (u v : IClock N) : ℕ :=
  ∑ i, (u i - v i).natAbs

def UnitClockStep {N : ℕ} (u v : IClock N) : Prop :=
  ∃ i : Fin N,
    v = Function.update u i (u i - 1) ∨ v = Function.update u i (u i + 1)

inductive UnitClockPath {N : ℕ} : IClock N → IClock N → Type
  | nil (u : IClock N) (hu : IValid u) : UnitClockPath u u
  | step (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : IClock N} (tail : UnitClockPath v z) :
      UnitClockPath u z

def unitClockLength {N : ℕ} {u v : IClock N} : UnitClockPath u v → ℕ
  | .nil _ _ => 0
  | .step _ _ _ _ _ tail => unitClockLength tail + 1

theorem clockSteps_cast {N : ℕ} (u v : IClock N) :
    (clockSteps u v : ℝ) = il1 u v := by
  unfold clockSteps il1
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

theorem lower_leftmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : v i < u i)
    (left : ∀ j, j < i → u j ≤ v j) :
    IValid (Function.update u i (u i - 1)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      have h := hv.1 i
      omega
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp only [Function.update_self]
        omega
      · simp only [Function.update_self, Function.update_of_ne hb]
        have h := hu.2 i b hab
        omega
    · by_cases hb : b = i
      · subst b
        have hai : a < i := lt_of_le_of_ne hab ha
        have hleft := left a hai
        have h := hv.2 a i hab
        simp only [Function.update_of_ne ha, Function.update_self]
        omega
      · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hu.2 a b hab

theorem raise_rightmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : u i < v i)
    (right : ∀ j, i < j → v j ≤ u j) :
    IValid (Function.update u i (u i + 1)) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      have h := hu.1 i
      omega
    · simpa only [Function.update_of_ne hj] using hu.1 j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp only [Function.update_self]
        omega
      · have hib : i < b := lt_of_le_of_ne hab (Ne.symm hb)
        have hright := right b hib
        have h := hv.2 i b hab
        simp only [Function.update_self, Function.update_of_ne hb]
        omega
    · by_cases hb : b = i
      · subst b
        have h := hu.2 a i hab
        simp only [Function.update_of_ne ha, Function.update_self]
        omega
      · simpa only [Function.update_of_ne ha, Function.update_of_ne hb] using hu.2 a b hab

theorem lower_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : v i < u i) :
    clockSteps (Function.update u i (u i - 1)) v + 1 = clockSteps u v := by
  have hri : (v i : ℝ) + 1 ≤ (u i : ℝ) := by
    exact_mod_cast (show v i + 1 ≤ u i by omega)
  have each : ∀ j : Fin N,
      |(u j : ℝ) - (v j : ℝ)| =
      |((Function.update u i (u i - 1)) j : ℝ) - (v j : ℝ)| +
        if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Int.cast_sub, Int.cast_one, ite_true]
      rw [abs_of_nonneg (by linarith : 0 ≤ (u i : ℝ) - (v i : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (u i : ℝ) - 1 - (v i : ℝ))]
      ring
    · simp [Function.update_of_ne hj, hj]
  have he : il1 u v = il1 (Function.update u i (u i - 1)) v + 1 := by
    unfold il1
    simp_rw [each]
    rw [Finset.sum_add_distrib]
    simp
  have hc : (clockSteps (Function.update u i (u i - 1)) v : ℝ) + 1 =
      (clockSteps u v : ℝ) := by rw [clockSteps_cast, clockSteps_cast]; exact he.symm
  exact_mod_cast hc

theorem raise_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : u i < v i) :
    clockSteps (Function.update u i (u i + 1)) v + 1 = clockSteps u v := by
  have hri : (u i : ℝ) + 1 ≤ (v i : ℝ) := by
    exact_mod_cast (show u i + 1 ≤ v i by omega)
  have each : ∀ j : Fin N,
      |(u j : ℝ) - (v j : ℝ)| =
      |((Function.update u i (u i + 1)) j : ℝ) - (v j : ℝ)| +
        if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, Int.cast_add, Int.cast_one, ite_true]
      rw [abs_of_nonpos (by linarith : (u i : ℝ) - (v i : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (u i : ℝ) + 1 - (v i : ℝ) ≤ 0)]
      ring
    · simp [Function.update_of_ne hj, hj]
  have he : il1 u v = il1 (Function.update u i (u i + 1)) v + 1 := by
    unfold il1
    simp_rw [each]
    rw [Finset.sum_add_distrib]
    simp
  have hc : (clockSteps (Function.update u i (u i + 1)) v : ℝ) + 1 =
      (clockSteps u v : ℝ) := by rw [clockSteps_cast, clockSteps_cast]; exact he.symm
  exact_mod_cast hc

/-- One legal greedy step reduces the exact integer Manhattan potential. -/
theorem decreasing_clock_step {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (hne : u ≠ v) :
    ∃ u' : IClock N, IValid u' ∧ UnitClockStep u u' ∧
      clockSteps u' v + 1 = clockSteps u v := by
  classical
  let excess : Finset (Fin N) := Finset.univ.filter fun i => v i < u i
  by_cases ho : excess.Nonempty
  · let i := excess.min' ho
    have him : i ∈ excess := Finset.min'_mem excess ho
    have hi : v i < u i := (Finset.mem_filter.mp him).2
    have hleft : ∀ j, j < i → u j ≤ v j := by
      intro j hji
      by_contra hj
      have hju : v j < u j := lt_of_not_ge hj
      have hjm : j ∈ excess := by simp [excess, hju]
      have hij : i ≤ j := Finset.min'_le excess j hjm
      exact (not_le_of_gt hji) hij
    exact ⟨Function.update u i (u i - 1), lower_leftmost_valid hu hv i hi hleft,
      ⟨i, Or.inl rfl⟩, lower_potential u v i hi⟩
  · let under : Finset (Fin N) := Finset.univ.filter fun i => u i < v i
    have hun : under.Nonempty := by
      by_contra hnone
      apply hne
      funext i
      have hlo : ¬v i < u i := by
        intro hi
        exact ho ⟨i, by simp [excess, hi]⟩
      have hhi : ¬u i < v i := by
        intro hi
        exact hnone ⟨i, by simp [under, hi]⟩
      omega
    let i := under.max' hun
    have him : i ∈ under := Finset.max'_mem under hun
    have hi : u i < v i := (Finset.mem_filter.mp him).2
    have hright : ∀ j, i < j → v j ≤ u j := by
      intro j hij
      by_contra hj
      have hju : u j < v j := lt_of_not_ge hj
      have hjm : j ∈ under := by simp [under, hju]
      have hji : j ≤ i := Finset.le_max' under j hjm
      exact (not_le_of_gt hij) hji
    exact ⟨Function.update u i (u i + 1), raise_rightmost_valid hu hv i hi hright,
      ⟨i, Or.inr rfl⟩, raise_potential u v i hi⟩

/-- Every compact integer segment expands to exactly its Manhattan number of
ordinary unit time changes, staying strictly ordered and positive throughout. -/
theorem integer_manhattan_expansion {N : ℕ} (u v : IClock N)
    (hu : IValid u) (hv : IValid v) :
    ∃ p : UnitClockPath u v, (unitClockLength p : ℝ) = il1 u v := by
  have main : ∀ k : ℕ, ∀ u : IClock N, IValid u → clockSteps u v = k →
      ∃ p : UnitClockPath u v, unitClockLength p = clockSteps u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro a ha hk
        by_cases heq : a = v
        · subst a
          exact ⟨.nil v hv, by simp [unitClockLength, clockSteps]⟩
        · rcases decreasing_clock_step ha hv heq with ⟨b, hb, hmove, hdrop⟩
          have hlt : clockSteps b v < k := by omega
          rcases ih (clockSteps b v) hlt b hb rfl with ⟨p, hp⟩
          refine ⟨.step a b ha hb hmove p, ?_⟩
          simp only [unitClockLength, hp]
          exact hdrop
  rcases main (clockSteps u v) u hu rfl with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  rw [hp, clockSteps_cast]

end

end TimeTreeLimit

/- Source module: TimeTreeLimit.Program -/
namespace TimeTreeLimit
noncomputable section

/-- The elementary algebra behind the rank-slack change of variables. -/
theorem max_translate (a b c : ℝ) : max (a+c) (b+c) = max a b + c := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left hba, max_eq_left (by linarith)]

theorem stair_embed {N : ℕ} (δ : ℝ) (u : IClock N) :
    stair δ (slack δ u) = embed δ u := by
  funext i
  simp only [stair,slack,embed]
  ring

/-- Every actual raise/cross/settle clock operation is conjugated to its
zero-unit version by subtracting the occupied-rank staircase. -/
theorem step_clock_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (stair δ u) (stair δ v) =
      stair δ (stepClock 0 e u v) := by
  cases e with
  | raise i =>
      funext j
      by_cases hij : i ≤ j
      · simp only [stepClock,stair,if_pos hij,mul_zero,add_zero]
        have h : v i + (i.val:ℝ)*δ + ((j.val:ℝ)-i.val)*δ =
            v i + (j.val:ℝ)*δ := by ring
        rw [h,max_translate]
      · simp [stepClock,stair,hij]
  | cross i =>
      funext j
      by_cases e : j = i.hi
      · subst j
        simp only [stepClock,stair,Function.update_self,add_zero]
        simp only [Slot.lo,Slot.hi]
        push_cast
        ring
      · simp [stepClock,stair,Function.update,e]
  | settle i =>
      funext j
      by_cases e : j = i
      · subst j; simp [stepClock,stair]
      · simp [stepClock,stair,Function.update,e]

/-- Length changes keep their cost; a crossing adds exactly the mesh width. -/
theorem step_cost_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (stair δ u) (stair δ v) =
      stepCost 0 e u v + δ*eventCross e := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_stair,eventCross,mul_zero,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [stair]
      ring
  | cross i =>
      simp only [stepCost,stair,eventCross,mul_one,Slot.lo,Slot.hi]
      push_cast
      ring
  | settle i => simp [stepCost,stair,eventCross]

/-- Exact full-program identity, including its final clock state. This is an
algebraic theorem for every finite schedule, with no validity assumptions. -/
theorem execute_stair {N : ℕ} (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (stair δ u) (stair δ v) =
      (stair δ (execute 0 es u v).1,
        (execute 0 es u v).2 + δ*(crossings es : ℝ)) := by
  induction es generalizing u with
  | nil => simp [execute,crossings]
  | cons e es ih =>
      simp only [execute,step_clock_stair]
      rw [ih,step_cost_stair]
      apply Prod.ext
      · rfl
      · cases e <;> simp only [crossings,eventCross,Nat.cast_add,Nat.cast_one] <;> ring

/-- The graph's extra rank charge is exactly the number of ranked crossings. -/
theorem grid_program_decomposition {N : ℕ} (δ : ℝ) (es : List (Event N))
    (u v : IClock N) :
    (execute δ es (embed δ u) (embed δ v)).2 =
      value es (slack δ u) (slack δ v) + δ*(crossings es : ℝ) := by
  rw [← stair_embed δ u,← stair_embed δ v,execute_stair]
  rfl

theorem continuous_step_clock {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepClock δ e p.1 p.2) := by
  apply continuous_pi
  intro j
  cases e with
  | raise i =>
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        fun_prop
      · simp only [stepClock,if_neg h]
        fun_prop
  | cross i =>
      by_cases h : j = i.hi
      · subst j
        simp only [stepClock,Function.update_self]
        fun_prop
      · simp only [stepClock,Function.update_of_ne h]
        fun_prop
  | settle i =>
      by_cases h : j = i
      · subst j
        simp only [stepClock,Function.update_self]
        fun_prop
      · simp only [stepClock,Function.update_of_ne h]
        fun_prop

theorem continuous_step_cost {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepCost δ e p.1 p.2) := by
  have hs := continuous_step_clock δ e
  cases e with
  | raise i =>
      simp only [stepCost]
      apply continuous_finsetSum
      intro j hj
      exact ((continuous_apply j).comp hs).sub (by fun_prop)
  | cross i => simp only [stepCost]; fun_prop
  | settle i => simp only [stepCost]; fun_prop

/-- The zero-unit value is continuous even at simultaneous-time faces. -/
theorem continuous_execute {N : ℕ} (δ : ℝ) (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => execute δ es p.1 p.2) := by
  induction es with
  | nil => simp only [execute]; fun_prop
  | cons e es ih =>
      have ht : Continuous (fun p : Clock N × Clock N =>
          execute δ es (stepClock δ e p.1 p.2) p.2) :=
        ih.comp ((continuous_step_clock δ e).prodMk continuous_snd)
      exact ht.fst.prodMk ((continuous_step_cost δ e).add ht.snd)

theorem continuous_value {N : ℕ} (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => value es p.1 p.2) :=
  (continuous_execute 0 es).snd

theorem max_scale {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    max (a*x) (a*y) = a*max x y := by
  by_cases h : x ≤ y
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · have h' : y ≤ x := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left h',max_eq_left (mul_le_mul_of_nonneg_left h' ha)]

theorem step_clock_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      fun j => a*stepClock δ e u v j := by
  cases e with
  | raise i =>
      funext j
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        rw [show a*v i + ((j.val:ℝ)-i.val)*(a*δ) =
          a*(v i + ((j.val:ℝ)-i.val)*δ) by ring,max_scale ha]
      · simp [stepClock,h]
  | cross i =>
      funext j
      by_cases h : j = i.hi
      · subst j; simp [stepClock,mul_add]
      · simp [stepClock,Function.update,h]
  | settle i =>
      funext j
      by_cases h : j = i
      · subst j; simp [stepClock]
      · simp [stepClock,Function.update,h]

theorem step_cost_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      a*stepCost δ e u v := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_scale ha,mul_sub,Finset.mul_sum]
  | cross i => simp [stepCost,mul_sub]
  | settle i => simp [stepCost,mul_sub]

theorem execute_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute (a*δ) es (fun j => a*u j) (fun j => a*v j) =
      ((fun j => a*(execute δ es u v).1 j), a*(execute δ es u v).2) := by
  induction es generalizing u with
  | nil => simp [execute]
  | cons e es ih =>
      simp only [execute,step_clock_scale ha]
      rw [ih,step_cost_scale ha]
      simp only [mul_add]

theorem value_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (es : List (Event N)) (u v : Clock N) :
    value es (fun j => a*u j) (fun j => a*v j) = a*value es u v := by
  have h := congrArg Prod.snd (execute_scale ha 0 es u v)
  simpa only [value,mul_zero] using h

/-- Adding the same age to all internal nodes changes neither event costs
nor their total, including at degenerate faces. -/
theorem step_clock_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (fun j => u j+b) (fun j => v j+b) =
      fun j => stepClock δ e u v j+b := by
  cases e with
  | raise i =>
      funext j
      by_cases h : i ≤ j
      · simp only [stepClock,if_pos h]
        rw [show v i+b+((j.val:ℝ)-i.val)*δ = v i+((j.val:ℝ)-i.val)*δ+b by ring,
          max_translate]
      · simp [stepClock,h]
  | cross i =>
      funext j
      by_cases h : j = i.hi
      · subst j; simp [stepClock]; ring
      · simp [stepClock,Function.update,h]
  | settle i =>
      funext j
      by_cases h : j = i
      · subst j; simp [stepClock]
      · simp [stepClock,Function.update,h]

theorem step_cost_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (fun j => u j+b) (fun j => v j+b) = stepCost δ e u v := by
  cases e with
  | raise i =>
      simp only [stepCost,step_clock_translate]
      apply Finset.sum_congr rfl
      intro j hj
      ring
  | cross i => simp [stepCost]
  | settle i => simp [stepCost]

theorem execute_translate {N : ℕ} (b δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (fun j => u j+b) (fun j => v j+b) =
      ((fun j => (execute δ es u v).1 j+b), (execute δ es u v).2) := by
  induction es generalizing u with
  | nil => simp [execute]
  | cons e es ih =>
      simp only [execute,step_clock_translate]
      rw [ih,step_cost_translate]

theorem value_translate {N : ℕ} (b : ℝ) (es : List (Event N)) (u v : Clock N) :
    value es (fun j => u j+b) (fun j => v j+b) = value es u v := by
  simpa only [value] using congrArg (fun x : Clock N × ℝ => x.2)
    (execute_translate b 0 es u v)

theorem max_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |max a b-max c d| ≤ ε := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  have h0 : max a b ≤ max c d+ε := by
    apply max_le
    · have := le_max_left c d; linarith
    · have := le_max_right c d; linarith
  have h1 : max c d ≤ max a b+ε := by
    apply max_le
    · have := le_max_left a b; linarith
    · have := le_max_right a b; linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem difference_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |(a-b)-(c-d)| ≤ 2*ε := by
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem step_clock_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    ∀ i, |stepClock 0 e u v i-stepClock 0 e u' v' i| ≤ ε := by
  intro j
  cases e with
  | raise i =>
      by_cases h : i ≤ j
      · simpa [stepClock,h] using max_close (hu j) (hv i)
      · simpa [stepClock,h] using hu j
  | cross i =>
      by_cases h : j = i.hi
      · subst j; simpa [stepClock] using hu i.lo
      · simpa [stepClock,Function.update,h] using hu j
  | settle i =>
      by_cases h : j = i
      · subst j; simpa [stepClock] using hv i
      · simpa [stepClock,Function.update,h] using hu j

theorem step_cost_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hε : 0 ≤ ε) (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    |stepCost 0 e u v-stepCost 0 e u' v'| ≤ 2*((N:ℝ)+1)*ε := by
  have hs := step_clock_close e hu hv
  cases e with
  | raise i =>
      simp only [stepCost,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j : Fin N, |(stepClock 0 (.raise i) u v j-u j)-
            (stepClock 0 (.raise i) u' v' j-u' j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, 2*ε := Finset.sum_le_sum (fun j _ => difference_close (hs j) (hu j))
        _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; nlinarith
  | cross i =>
      have h := difference_close (hu i.hi) (hu i.lo)
      have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      change |(u i.hi-u i.lo)-(u' i.hi-u' i.lo)| ≤ _
      nlinarith [mul_nonneg hN hε]
  | settle i =>
      have h := difference_close (hu i) (hv i)
      have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
      change |(u i-v i)-(u' i-v' i)| ≤ _
      nlinarith [mul_nonneg hN hε]

/-- An explicit perturbation bound, valid through every branch and every tie.
It supplies the analytic limit used in the metric-transfer theorem. -/
theorem execute_close {N : ℕ} (es : List (Event N))
    {u v u' v' : Clock N} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    (∀ i, |(execute 0 es u v).1 i-(execute 0 es u' v').1 i| ≤ ε) ∧
    |(execute 0 es u v).2-(execute 0 es u' v').2| ≤
      2*((N:ℝ)+1)*(es.length:ℝ)*ε := by
  induction es generalizing u u' with
  | nil => simpa [execute] using And.intro hu (show |(0:ℝ)-0| ≤ 0 by norm_num)
  | cons e es ih =>
      have hclock := step_clock_close e hu hv
      have htail := ih hclock
      have hcost := step_cost_close e hε hu hv
      constructor
      · exact htail.1
      · have hadd := abs_add_le
          (stepCost 0 e u v-stepCost 0 e u' v')
          ((execute 0 es (stepClock 0 e u v) v).2-
            (execute 0 es (stepClock 0 e u' v') v').2)
        simp only [execute,List.length_cons,Nat.cast_add,Nat.cast_one]
        have heq : stepCost 0 e u v+(execute 0 es (stepClock 0 e u v) v).2-
            (stepCost 0 e u' v'+(execute 0 es (stepClock 0 e u' v') v').2) =
            (stepCost 0 e u v-stepCost 0 e u' v')+
            ((execute 0 es (stepClock 0 e u v) v).2-
            (execute 0 es (stepClock 0 e u' v') v').2) := by ring
        rw [heq]
        nlinarith [htail.2]

end

end TimeTreeLimit

/- Source module: TimeTreeLimit.Metric -/
namespace TimeTreeLimit
noncomputable section

def gridValue {N : ℕ} (es : List (Event N)) (δ : ℝ) (u v : Clock N) : ℝ :=
  (execute 1 es (embed 1 (quantize δ u)) (embed 1 (quantize δ v))).2

theorem scaled_grid_program {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : IClock N) :
    δ*(execute 1 es (embed 1 u) (embed 1 v)).2 =
      value es (slack δ u) (slack δ v)+δ*(crossings es:ℝ) := by
  calc
    _ = (execute δ es (embed δ u) (embed δ v)).2 := by
      have h := congrArg Prod.snd (execute_scale hδ 1 es (embed 1 u) (embed 1 v))
      unfold embed at h ⊢
      simpa only [mul_one,one_mul] using h.symm
    _ = _ := grid_program_decomposition δ es u v

/-- Quantitative convergence follows from proved program perturbation bounds;
no analytic approximation hypothesis is left external. -/
theorem grid_value_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (es : List (Event N)) (u v : Clock N) :
    |δ*gridValue es δ u v-value es u v| ≤
      (2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ))*δ := by
  have h := (execute_close es (le_of_lt hδ)
    (fun i => roundedSlack_error hδ u i)
    (fun i => roundedSlack_error hδ v i)).2
  change |value es (roundedSlack δ u) (roundedSlack δ v)-value es u v| ≤ _ at h
  unfold gridValue
  rw [scaled_grid_program (le_of_lt hδ)]
  change |value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
      value es u v| ≤ _
  have hadd := abs_add_le
    (value es (roundedSlack δ u) (roundedSlack δ v)-value es u v)
    (δ*(crossings es:ℝ))
  rw [abs_of_nonneg (mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg _))] at hadd
  have heq : value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
      value es u v =
      (value es (roundedSlack δ u) (roundedSlack δ v)-value es u v)+δ*(crossings es:ℝ) := by ring
  rw [heq]
  nlinarith

theorem grid_value_small_error {N : ℕ} (es : List (Event N)) (u v : Clock N) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ*gridValue es δ u v-value es u v| ≤ ε := by
  intro ε hε
  let B : ℝ := 2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBp : 0 < B+1 := by linarith
  let δ := ε/(B+1)
  have hδ : 0 < δ := div_pos hε hBp
  have heq : δ*(B+1) = ε := div_mul_cancel₀ _ (ne_of_gt hBp)
  have hbδ : 0 ≤ B*δ := mul_nonneg hB (le_of_lt hδ)
  refine ⟨δ,hδ,by nlinarith,?_⟩
  have h := grid_value_error hδ es u v
  change |δ*gridValue es δ u v-value es u v| ≤ B*δ at h
  exact le_trans h (by nlinarith)

/-- Only the published integer FindPath+ shortestness is an external premise.
The continuous L1 metric identification, including tied times, is proved here. -/
theorem distance_eq_value {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  apply distance_eq_grid_limit hu hv (gridValue es · u v) (value es u v)
  · intro δ hδ
    exact source _ _ (quantize_valid hδ hu) (quantize_valid hδ hv)
  · exact grid_value_small_error es u v

/-- The theorem is instantiated on the actual maximal coalescent-chain
encoding of ranked phylogenetic trees, not only an unnamed graph. -/
theorem ranked_tree_l1_value {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum ChamberAdj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v :=
  distance_eq_value es source hu hv

/-- Exact rank-slack decomposition for arbitrary discrete inputs. -/
theorem grid_distance_decomposition {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    (execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance Adj l1 (c,slack 1 p) (d,slack 1 q)+(crossings es:ℝ) := by
  rw [grid_program_decomposition,
    ← distance_eq_value es source (slack_cone (by norm_num) hp) (slack_cone (by norm_num) hq)]
  simp

def centeredClock {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => δ*((Int.floor (u i/δ):ℝ)+1/2)

theorem centered_clock_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (centeredClock δ u) := by
  constructor
  · intro i
    have hf : (0:ℤ) ≤ Int.floor (u i/δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hu.1 i) (le_of_lt hδ))
    have hr : (0:ℝ) ≤ (Int.floor (u i/δ):ℝ) := by exact_mod_cast hf
    exact mul_nonneg (le_of_lt hδ) (by linarith)
  · intro i j hij
    have hf := Int.floor_mono (div_le_div_of_nonneg_right (hu.2 hij) (le_of_lt hδ))
    have hr : (Int.floor (u i/δ):ℝ) ≤ (Int.floor (u j/δ):ℝ) := by exact_mod_cast hf
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)

theorem centered_clock_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |centeredClock δ u i-u i| ≤ δ/2 := by
  have hf := Int.floor_le (u i/δ)
  have hc := Int.lt_floor_add_one (u i/δ)
  have hlo : (Int.floor (u i/δ):ℝ)*δ ≤ u i := (le_div_iff₀ hδ).mp hf
  have hhi : u i < ((Int.floor (u i/δ):ℝ)+1)*δ := (div_lt_iff₀ hδ).mp hc
  unfold centeredClock
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem centered_clock_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (centeredClock δ u) ≤ (N:ℝ)*δ/2 := by
  calc
    _ ≤ ∑ _i : Fin N, δ/2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [abs_sub_comm] using centered_clock_error hδ u i
    _ = _ := by simp; ring

theorem rounded_centered {N : ℕ} (δ : ℝ) (u : Clock N) :
    roundedSlack δ u = fun i => centeredClock δ u i+δ/2 := by
  funext i
  rw [roundedSlack_formula]
  simp only [centeredClock]
  ring

/-- Centering the same grid values removes the common translation. -/
theorem corrected_grid_value {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : Clock N) :
    δ*gridValue es δ u v-δ*(crossings es:ℝ) =
      value es (centeredClock δ u) (centeredClock δ v) := by
  unfold gridValue
  rw [scaled_grid_program hδ]
  change value es (roundedSlack δ u) (roundedSlack δ v)+δ*(crossings es:ℝ)-
    δ*(crossings es:ℝ) = _
  rw [rounded_centered,rounded_centered,value_translate]
  ring

theorem walk_exists_from_source {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    Nonempty (Walk Adj (c,u) (d,v)) := by
  rcases (source _ _ (quantize_valid (by norm_num : (0:ℝ)<1) hu)
    (quantize_valid (by norm_num : (0:ℝ)<1) hv)).1 with ⟨q,hq⟩
  exact ⟨closeGridWalk hu hv 1 (by norm_num) q⟩

/-- The corrected discretization error is at most N*delta. The coefficient N
is sharp; the factor 2 from independent uncentered rounding is unnecessary. -/
theorem corrected_grid_error {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-distance Adj l1 (c,u) (d,v)| ≤
      (N:ℝ)*δ := by
  have hcu := centered_clock_cone hδ hu
  have hcv := centered_clock_cone hδ hv
  have h := distance_l1_endpoints_lipschitz hu hv hcu hcv
    (walk_exists_from_source es source hu hv)
    (walk_exists_from_source es source hcu hcv)
  have eu := centered_clock_l1_error hδ u
  have ev := centered_clock_l1_error hδ v
  rw [corrected_grid_value (le_of_lt hδ),
    ← distance_eq_value es source hcu hcv]
  rw [abs_sub_comm]
  linarith

theorem uncorrected_grid_interval {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    ((crossings es:ℝ)-N)*δ ≤ δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ∧
    δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ≤ ((crossings es:ℝ)+N)*δ := by
  have h := abs_le.mp (corrected_grid_error es source hu hv hδ)
  constructor <;> nlinarith [h.1,h.2]

/-- A computable exact L1 value brackets the original Euclidean metric. -/
theorem euclidean_value_certificate {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance Adj l2 (c,u) (d,v) ∧
      distance Adj l2 (c,u) (d,v) ≤ value es u v := by
  have h := distance_norm_comparison hN (walk_exists_from_source es source hu hv)
  rw [distance_eq_value es source hu hv] at h
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  refine ⟨?_,h.1⟩
  apply (div_le_iff₀ hs).mpr
  nlinarith [h.2]

end

end TimeTreeLimit

/- Source module: TimeTreeLimit.UnitGrid -/
/-! Ordinary DCT unit moves and the exact bridge to compact GridWalk paths. -/
namespace TimeTreeLimit

noncomputable section

inductive UnitGridWalk {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop) :
    (C × IClock N) → (C × IClock N) → Type _
  | nil (c : C) (u : IClock N) (hu : IValid u) : UnitGridWalk Adj (c,u) (c,u)
  | time (c : C) (u v : IClock N) (hu : IValid u) (hv : IValid v)
      (move : UnitClockStep u v) {z : C × IClock N}
      (tail : UnitGridWalk Adj (c,v) z) : UnitGridWalk Adj (c,u) z
  | facet (c d : C) (i : Slot N) (u : IClock N) (hu : IValid u)
      (unit : u i.hi = u i.lo + 1) (edge : Adj i c d)
      {z : C × IClock N} (tail : UnitGridWalk Adj (d,u) z) :
      UnitGridWalk Adj (c,u) z

def unitGridCost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : UnitGridWalk Adj x y) : ℝ := by
  induction w with
  | nil => exact 0
  | time _ _ _ _ _ _ _ total => exact 1 + total
  | facet _ _ _ _ _ _ _ _ total => exact 1 + total

def prependClockPath {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {c : C} {u v : IClock N} {z : C × IClock N} :
    UnitClockPath u v → UnitGridWalk Adj (c,v) z → UnitGridWalk Adj (c,u) z
  | .nil _ _, q => q
  | .step a b ha hb move tail, q => .time c a b ha hb move (prependClockPath tail q)

theorem prependClockPath_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c : C} {u v : IClock N} {z : C × IClock N}
    (p : UnitClockPath u v) (q : UnitGridWalk Adj (c,v) z) :
    unitGridCost (prependClockPath p q) = (unitClockLength p : ℝ) + unitGridCost q := by
  induction p with
  | nil a ha => simp [prependClockPath, unitClockLength]
  | @step a b ha hb move v tail ih =>
      change 1 + unitGridCost (prependClockPath tail q) =
        ((unitClockLength tail + 1 : ℕ) : ℝ) + unitGridCost q
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring

def expandGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : GridWalk Adj x y → UnitGridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      prependClockPath (Classical.choose (integer_manhattan_expansion u v hu hv))
        (expandGridWalk tail)
  | .facet c d i u hu unit edge tail =>
      .facet c d i u hu unit edge (expandGridWalk tail)

theorem expandGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : GridWalk Adj x y) :
    unitGridCost (expandGridWalk p) = gridCost p := by
  induction p with
  | nil c u hu => rfl
  | @segment c u v hu hv z tail ih =>
      simp only [expandGridWalk, gridCost, prependClockPath_cost, ih,
        Classical.choose_spec (integer_manhattan_expansion u v hu hv)]
  | @facet c d i u hu unit edge z tail ih =>
      change 1 + unitGridCost (expandGridWalk tail) = 1 + gridCost tail
      rw [ih]

theorem unit_clock_step_l1 {N : ℕ} {u v : IClock N} (move : UnitClockStep u v) :
    il1 u v = 1 := by
  classical
  rcases move with ⟨i, heq | heq⟩
  · subst v
    have each : ∀ j : Fin N,
        |(u j : ℝ) - ((Function.update u i (u i - 1)) j : ℝ)| =
          if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Int.cast_sub, Int.cast_one, ite_true]
        rw [show (u i : ℝ) - ((u i : ℝ) - 1) = 1 by ring]
        norm_num
      · simp [Function.update_of_ne hj, hj]
    unfold il1
    simp_rw [each]
    simp
  · subst v
    have each : ∀ j : Fin N,
        |(u j : ℝ) - ((Function.update u i (u i + 1)) j : ℝ)| =
          if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Int.cast_add, Int.cast_one, ite_true]
        rw [show (u i : ℝ) - ((u i : ℝ) + 1) = -1 by ring]
        norm_num
      · simp [Function.update_of_ne hj, hj]
    unfold il1
    simp_rw [each]
    simp

def compressUnitGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → GridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .time c u v hu hv _ tail => .segment c u v hu hv (compressUnitGridWalk tail)
  | .facet c d i u hu unit edge tail => .facet c d i u hu unit edge (compressUnitGridWalk tail)

theorem compressUnitGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : UnitGridWalk Adj x y) :
    gridCost (compressUnitGridWalk p) = unitGridCost p := by
  induction p with
  | nil c u hu => rfl
  | @time c u v hu hv move z tail ih =>
      simp only [compressUnitGridWalk, gridCost, unitGridCost, unit_clock_step_l1 move, ih]
  | @facet c d i u hu unit edge z tail ih =>
      simp only [compressUnitGridWalk, gridCost, unitGridCost, ih]

def UnitGridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : UnitGridWalk Adj x y, unitGridCost q = D) ∧
    ∀ q : UnitGridWalk Adj x y, D ≤ unitGridCost q

/-- Thus the only shortestness premise in the metric theorem can be the
published statement for literal unit DCT moves, with no extra macro premise. -/
theorem grid_minimum_iff_unit_minimum {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × IClock N} {D : ℝ} :
    GridMinimum Adj x y D ↔ UnitGridMinimum Adj x y D := by
  constructor
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨expandGridWalk p, by rw [expandGridWalk_cost, hp]⟩, ?_⟩
    intro q
    simpa only [compressUnitGridWalk_cost] using hmin (compressUnitGridWalk q)
  · rintro ⟨⟨p, hp⟩, hmin⟩
    refine ⟨⟨compressUnitGridWalk p, by rw [compressUnitGridWalk_cost, hp]⟩, ?_⟩
    intro q
    simpa only [expandGridWalk_cost] using hmin (expandGridWalk q)

/-- Full continuous-distance conclusion with original unit-move shortestness
as the sole imported algorithmic premise. -/
theorem distance_eq_value_from_unit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  apply distance_eq_value es _ hu hv
  intro p q hp hq
  exact grid_minimum_iff_unit_minimum.mpr (source p q hp hq)

end

end TimeTreeLimit

/- Source module: CaterpillarDistance.Probes -/
/-! The explicit-input obstruction to the catalogue's sublinear transcription.
The transcript lemma applies to deterministic exact input-probe algorithms. -/
namespace CaterpillarDistance

noncomputable section

def baselineClock (N : ℕ) : TimeTreeLimit.IClock N :=
  fun i => 3*((i.val : ℤ)+1)

def raisedClock {N : ℕ} (j : Fin N) : TimeTreeLimit.IClock N :=
  Function.update (baselineClock N) j (baselineClock N j+1)

theorem baseline_valid (N : ℕ) : TimeTreeLimit.IValid (baselineClock N) := by
  constructor
  · intro i
    dsimp [baselineClock]
    omega
  · intro i j hij
    have hv : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    dsimp [baselineClock]
    omega

theorem raised_valid {N : ℕ} (k : Fin N) : TimeTreeLimit.IValid (raisedClock k) := by
  classical
  constructor
  · intro i
    by_cases hi : i=k
    · subst i
      simp only [raisedClock,Function.update_self,baselineClock]
      omega
    · simp only [raisedClock,Function.update_of_ne hi,baselineClock]
      omega
  · intro i j hij
    have hv : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    by_cases hi : i=k
    · subst i
      by_cases hj : j=k
      · subst j
        simp
      · have hvne : k.val ≠ j.val := fun he => hj (Fin.ext he.symm)
        have hvne' : (k.val : ℤ) ≠ j.val := by exact_mod_cast hvne
        have hvlt : (k.val : ℤ) < j.val := by omega
        simp only [raisedClock,Function.update_self,Function.update_of_ne hj,baselineClock]
        omega
    · by_cases hj : j=k
      · subst j
        simp only [raisedClock,Function.update_self,Function.update_of_ne hi,baselineClock]
        omega
      · simp only [raisedClock,Function.update_of_ne hi,Function.update_of_ne hj,baselineClock]
        omega

theorem raised_clock_unit {N : ℕ} (j : Fin N) :
    TimeTreeLimit.il1 (baselineClock N) (raisedClock j) = 1 := by
  apply TimeTreeLimit.unit_clock_step_l1
  exact ⟨j,Or.inr rfl⟩

theorem raised_differs {N : ℕ} (j : Fin N) : raisedClock j ≠ baselineClock N := by
  intro heq
  have h := congrFun heq j
  simp only [raisedClock,Function.update_self] at h
  omega

/-- If all inputs agreeing on a transcript's queried coordinates receive its
baseline answer, exact answers on one-coordinate perturbations force every
coordinate into that transcript. This is an information lemma, not a runtime
claim about Python. -/
theorem all_clocks_necessary {N : ℕ} (queried : Finset (Fin N))
    (answer : TimeTreeLimit.IClock N → ℤ)
    (same_transcript : ∀ q, (∀ i ∈ queried, q i=baselineClock N i) →
      answer q=answer (baselineClock N))
    (correct_zero : answer (baselineClock N)=0)
    (correct_unit : ∀ j, answer (raisedClock j)=1) : queried=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  by_contra hj
  have agree : ∀ i ∈ queried, raisedClock j i=baselineClock N i := by
    intro i hi
    have hij : i ≠ j := by intro he; subst i; exact hj hi
    exact Function.update_of_ne hij _ _
  have equality := same_transcript (raisedClock j) agree
  rw [correct_unit j,correct_zero] at equality
  omega

end

end CaterpillarDistance

/- Source module: CaterpillarDistance.SourceBridge -/
/-! Exact bridge from concrete prefix-clade unit moves to the profile formula.
The source input is literal discrete unit-move shortestness for the fixed
FindPath schedule, restricted using published DCT caterpillar convexity. -/
namespace CaterpillarDistance

noncomputable section

theorem catOf_chosen {n : ℕ} (c : CatChamber n) : catOfOrder (chosenOrder c)=c := by
  apply cat_ext
  funext j
  exact (chosenOrder_realizes c j).symm

theorem same_profile_gallery {n : ℕ} (c d : CatChamber n)
    (u v : TimeTreeLimit.Clock (n+1)) (hu : TimeTreeLimit.Cone u)
    (hv : TimeTreeLimit.Cone v) (heq : catProfile c u hu=catProfile d v hv) :
    ∃ p : TimeTreeLimit.Walk CatAdj (c,u) (d,v),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 p=0 := by
  let h := catProfile c u hu
  have hc : InFine (chosenOrder c) h :=
    catProfile_inFine c (chosenOrder c) (chosenOrder_realizes c) u hu
  have hd : InFine (chosenOrder d) h := by
    dsimp [h]
    rw [heq]
    exact catProfile_inFine d (chosenOrder d) (chosenOrder_realizes d) v hv
  have cu : fineClocks (chosenOrder c) h=u :=
    catProfile_clocks c (chosenOrder c) (chosenOrder_realizes c) u hu
  have cv : fineClocks (chosenOrder d) h=v := by
    dsimp [h]
    rw [heq]
    exact catProfile_clocks d (chosenOrder d) (chosenOrder_realizes d) v hv
  have gallery := zero_tie_gallery h (chosenOrder c) (chosenOrder d) hc hd
  rw [catOf_chosen, catOf_chosen, cu, cv] at gallery
  exact gallery

theorem walk_realization {n : ℕ} {x y : CatChamber n × TimeTreeLimit.Clock (n+1)}
    (p : TimeTreeLimit.Walk CatAdj x y) :
    ∀ (hx : TimeTreeLimit.Cone x.2) (hy : TimeTreeLimit.Cone y.2),
    ∃ q : FineWalk (catProfile x.1 x.2 hx) (catProfile y.1 y.2 hy),
      fineWalkCost q=TimeTreeLimit.walkCost TimeTreeLimit.l1 p := by
  induction p with
  | nil c u hu =>
      intro hx hy
      exact ⟨.nil (catProfile c u hx),rfl⟩
  | @segment c u v hu hv z tail ih =>
      intro hx hy
      obtain ⟨q,hq⟩ := ih hv hy
      refine ⟨.segment (chosenOrder c) (catProfile c u hx) (catProfile c v hv)
        (catProfile_inFine c (chosenOrder c) (chosenOrder_realizes c) u hx)
        (catProfile_inFine c (chosenOrder c) (chosenOrder_realizes c) v hv) q,?_⟩
      simp only [fineWalkCost,TimeTreeLimit.walkCost,hq,cat_segment_cost]
  | @facet c d i u hu tie edge z tail ih =>
      intro hx hy
      obtain ⟨q,hq⟩ := ih hu hy
      have eqp : catProfile c u hx=catProfile d u hu :=
        cat_facet_profile i c d u hu tie edge
      rw [eqp]
      exact ⟨q,hq⟩

theorem fine_walk_lift {n : ℕ} {h g : Profile (Fin (n+2))} (p : FineWalk h g) :
    ∀ (c d : CatChamber n) (u v : TimeTreeLimit.Clock (n+1))
      (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v),
      catProfile c u hu=h → catProfile d v hv=g →
    ∃ q : TimeTreeLimit.Walk CatAdj (c,u) (d,v),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 q=fineWalkCost p := by
  induction p with
  | nil h =>
      intro c d u v hu hv eh eg
      exact same_profile_gallery c d u v hu hv (eh.trans eg.symm)
  | @segment o h r hh hr z tail ih =>
      intro c d u v hu hv eh eg
      have ch := fineClocks_cone o h hh
      have cr := fineClocks_cone o r hr
      obtain ⟨last,hlast⟩ := ih (catOfOrder o) d (fineClocks o r) v cr hv
        (profile_from_fine o r hr) eg
      obtain ⟨first,hfirst⟩ := same_profile_gallery c (catOfOrder o) u (fineClocks o h)
        hu ch (eh.trans (profile_from_fine o h hh).symm)
      let rest : TimeTreeLimit.Walk CatAdj (catOfOrder o,fineClocks o h) (d,v) :=
        .segment (catOfOrder o) (fineClocks o h) (fineClocks o r) ch cr last
      refine ⟨TimeTreeLimit.appendWalk first rest,?_⟩
      rw [TimeTreeLimit.appendWalk_cost,hfirst]
      simp only [rest,TimeTreeLimit.walkCost,hlast,fineWalkCost,zero_add]
      rfl

theorem cat_metric_eq_fine {n : ℕ} (c d : CatChamber n)
    (u v : TimeTreeLimit.Clock (n+1)) (hu : TimeTreeLimit.Cone u)
    (hv : TimeTreeLimit.Cone v) :
    TimeTreeLimit.distance CatAdj TimeTreeLimit.l1 (c,u) (d,v)
      = fineDistance (catProfile c u hu) (catProfile d v hv) := by
  unfold TimeTreeLimit.distance fineDistance
  congr 1
  ext r
  constructor
  · rintro ⟨p,rfl⟩
    exact walk_realization p hu hv
  · rintro ⟨p,rfl⟩
    exact fine_walk_lift p c d u v hu hv rfl rfl

theorem cat_metric_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (c d : CatChamber n) (u v : TimeTreeLimit.Clock (n+1))
    (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v) :
    TimeTreeLimit.distance CatAdj TimeTreeLimit.l1 (c,u) (d,v)
      = formula (catProfile c u hu) (catProfile d v hv) := by
  rw [cat_metric_eq_fine c d u v hu hv,caterpillar_l1_formula subdivision]

def dctDistance {n : ℕ} (c : CatChamber n) (p : TimeTreeLimit.IClock (n+1))
    (d : CatChamber n) (q : TimeTreeLimit.IClock (n+1)) : ℝ :=
  sInf {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
    TimeTreeLimit.unitGridCost w=r}

theorem dct_minimum_value {n : ℕ} {c d : CatChamber n}
    {p q : TimeTreeLimit.IClock (n+1)} {D : ℝ}
    (minimum : TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q) D) :
    dctDistance c p d q=D := by
  rcases minimum with ⟨⟨w,hw⟩,lower⟩
  have bounded : BddBelow {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
      TimeTreeLimit.unitGridCost w=r} := by
    refine ⟨D,?_⟩
    rintro r ⟨p,rfl⟩
    exact lower p
  apply le_antisymm
  · exact csInf_le bounded ⟨w,hw⟩
  · have nonempty : {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
        TimeTreeLimit.unitGridCost w = r}.Nonempty := ⟨D, ⟨w, hw⟩⟩
    apply le_csInf nonempty
    rintro r ⟨p,rfl⟩
    exact lower p

def rankedClock (n : ℕ) : TimeTreeLimit.IClock (n+1) := fun i => (i.val : ℤ)+1

theorem rankedClock_valid (n : ℕ) : TimeTreeLimit.IValid (rankedClock n) := by
  constructor
  · intro i
    exact le_rfl
  · intro i j _
    dsimp [rankedClock]
    omega

def rankedDistance {n : ℕ} (c d : CatChamber n) : ℝ :=
  dctDistance c (rankedClock n) d (rankedClock n)

def slackProfile {n : ℕ} (c : CatChamber n) (p : TimeTreeLimit.IClock (n+1))
    (hp : TimeTreeLimit.IValid p) : Profile (Fin (n+2)) :=
  catProfile c (TimeTreeLimit.slack 1 p) (TimeTreeLimit.slack_cone (by norm_num) hp)

theorem ranked_slack_profile {n : ℕ} (c d : CatChamber n) :
    slackProfile c (rankedClock n) (rankedClock_valid n)
      = slackProfile d (rankedClock n) (rankedClock_valid n) := by
  apply profile_ext
  funext a
  simp [slackProfile,catProfile,TimeTreeLimit.slack,rankedClock]

theorem discrete_schedule_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2))
    {p q : TimeTreeLimit.IClock (n+1)} (hp : TimeTreeLimit.IValid p)
    (hq : TimeTreeLimit.IValid q) :
    dctDistance c p d q = formula (slackProfile c p hp) (slackProfile d q hq)
      + (TimeTreeLimit.crossings es : ℝ) := by
  rw [dct_minimum_value (source p q hp hq)]
  rw [TimeTreeLimit.grid_distance_decomposition es
    (fun u v hu hv => TimeTreeLimit.grid_minimum_iff_unit_minimum.mpr (source u v hu hv))
    hp hq]
  rw [cat_metric_formula subdivision]
  rfl

theorem ranked_distance_crossings (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2)) :
    rankedDistance c d=(TimeTreeLimit.crossings es : ℝ) := by
  unfold rankedDistance
  rw [discrete_schedule_formula subdivision es source
    (rankedClock_valid n) (rankedClock_valid n),ranked_slack_profile c d,formula_self,zero_add]

/-- The full claimed result on concrete prefix-clade trees and arbitrary
strict integer clocks. Only the published unit minimum and a general affine
interval subdivision foundation are external hypotheses. -/
theorem dct_caterpillar_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2))
    {p q : TimeTreeLimit.IClock (n+1)} (hp : TimeTreeLimit.IValid p)
    (hq : TimeTreeLimit.IValid q) :
    dctDistance c p d q = rankedDistance c d
      + formula (slackProfile c p hp) (slackProfile d q hq) := by
  rw [discrete_schedule_formula subdivision es source hp hq,
    ranked_distance_crossings subdivision es source]
  ring

end

end CaterpillarDistance

/- Source module: CompressedDCT.Defs -/
/-! Canonical definitions shared byte-for-byte with the independent Challenge.
The time profile is indexed from zero. A ranked rooted tree is unchanged during
length moves; its internal rank i receives clock value u i. -/
namespace CompressedDCT

abbrev Profile := ℕ → ℕ

def raised (r : ℕ) (u : Profile) : Profile := fun j => max (u j) (r + j)

def clearOne (k : ℕ) (u : Profile) : Profile :=
  fun j => if u j = k + j then u j + 1 else u j

def sweep (k : ℕ) : ℕ → Profile → Profile
  | 0, u => u
  | s + 1, u => clearOne (k + s) (sweep k s u)

def charge (N k : ℕ) (u : Profile) : ℕ :=
  ∑ j ∈ Finset.range N, if u j = k + j then 1 else 0

def sweepCharge (N k : ℕ) : ℕ → Profile → ℕ
  | 0, _ => 0
  | s + 1, u => sweepCharge N k s u + charge N (k + s) (sweep k s u)

def mass (N : ℕ) (u : Profile) : ℕ := ∑ j ∈ Finset.range N, u j

def ClockValid (N : ℕ) (u : Profile) : Prop :=
  (∀ i, i < N → 0 < u i) ∧
  (∀ i j, i < j → j < N → u i < u j)

def ClockStep (N : ℕ) (u v : Profile) : Prop :=
  ClockValid N u ∧ ClockValid N v ∧
    ∃ i, i < N ∧
      (v = Function.update u i (u i + 1) ∨
       u = Function.update v i (v i + 1))

inductive ClockPath (N : ℕ) : Profile → Profile → ℕ → Prop
  | refl (u) : ClockPath N u u 0
  | snoc {u v w k} : ClockPath N u v k → ClockStep N v w →
      ClockPath N u w (k + 1)

/-- The exact rooted binary shape, with an internal-rank label at each fork. -/
inductive Shape (α : Type*)
  | leaf : α → Shape α
  | fork : ℕ → Shape α → Shape α → Shape α
  deriving DecidableEq

def ranks {α : Type*} : Shape α → Finset ℕ
  | .leaf _ => ∅
  | .fork r a b => insert r (ranks a ∪ ranks b)

def Ranked {α : Type*} (N : ℕ) : Shape α → Prop
  | .leaf _ => True
  | .fork r a b => r < N ∧ Ranked N a ∧ Ranked N b ∧
      (∀ q ∈ ranks a ∪ ranks b, q < r)

def Timed {α : Type*} (u : Profile) : Shape α → Prop
  | .leaf _ => True
  | .fork r a b => 0 < u r ∧ Timed u a ∧ Timed u b ∧
      (∀ q ∈ ranks a ∪ ranks b, u q < u r)

def Laminar {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The phases of a target tree are indexed 0,...,N-1. At phase i,
there are at most N-1-i crossings and N-i upward length blocks.
This charge function also counts the final downward block. -/
def phaseBudget (N i : ℕ) : ℕ := (N - i) + 2 * (N - (i + 1)) + 1

/-- A phase's encountered occupied ranks, strictly decreasing toward i.
A list can be empty when no topology/rank event is needed. -/
def DescentRanks (N i : ℕ) (xs : List ℕ) : Prop :=
  xs.Pairwise (fun a b => b < a) ∧ ∀ j ∈ xs, i < j ∧ j < N

end CompressedDCT

namespace CompressedDCT

def rankBag {α : Type*} : Shape α → Multiset ℕ
  | .leaf _ => 0
  | .fork r x y => {r} + rankBag x + rankBag y

def leafBag {α : Type*} : Shape α → Multiset α
  | .leaf a => {a}
  | .fork _ x y => leafBag x + leafBag y

def Unique {α : Type*} (t : Shape α) : Prop :=
  (rankBag t).Nodup ∧ (leafBag t).Nodup

def DCTValid {α : Type*} (N : ℕ) (u : Profile) (t : Shape α) : Prop :=
  Ranked N t ∧ Unique t ∧ ranks t = Finset.range N ∧ ClockValid N u

def leaves {α : Type*} [DecidableEq α] : Shape α → Finset α
  | .leaf a => {a}
  | .fork _ x y => leaves x ∪ leaves y

def mapRanks {α : Type*} (f : ℕ → ℕ) : Shape α → Shape α
  | .leaf a => .leaf a
  | .fork r x y => .fork (f r) (mapRanks f x) (mapRanks f y)

def lca {α : Type*} [DecidableEq α] (a b : α) : Shape α → Option ℕ
  | .leaf _ => none
  | .fork r x y =>
      if a ∈ leaves x ∧ b ∈ leaves x then lca a b x
      else if a ∈ leaves y ∧ b ∈ leaves y then lca a b y
      else some r

inductive Subtree {α : Type*} (s : Shape α) : Shape α → Prop
  | here : Subtree s s
  | left {r x y} : Subtree s x → Subtree s (.fork r x y)
  | right {r x y} : Subtree s y → Subtree s (.fork r x y)

def RootBelow {α : Type*} (i : ℕ) : Shape α → Prop
  | .leaf _ => True
  | .fork r _ _ => r < i

/-- Concrete elementary topology/rank changes. Validity is required at both
ends, exactly as in the source graph; length moves use ClockStep. -/
inductive TopologyEvent {α : Type*} (N : ℕ) (u : Profile) :
    Shape α → Shape α → Prop
  | rank (i : ℕ) (t : Shape α)
      (h0 : DCTValid N u t)
      (h1 : DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t))
      (unit : u (i + 1) = u i + 1) :
      TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t)
  | nni (i : ℕ) (x y z : Shape α)
      (h0 : DCTValid N u (.fork (i + 1) (.fork i x y) z))
      (h1 : DCTValid N u (.fork (i + 1) (.fork i x z) y))
      (unit : u (i + 1) = u i + 1) :
      TopologyEvent N u (.fork (i + 1) (.fork i x y) z)
        (.fork (i + 1) (.fork i x z) y)

end CompressedDCT

namespace CompressedDCT

/-- Raise the high-ranked suffix, retaining the original off-domain values. -/
def suffix (N k : ℕ) (u v : Profile) : Profile :=
  fun j => if k ≤ j ∧ j < N then v j else u j

end CompressedDCT

namespace CompressedDCT

inductive Context (α : Type*)
  | hole
  | left : ℕ → Context α → Shape α → Context α
  | right : ℕ → Shape α → Context α → Context α

def plug {α : Type*} : Context α → Shape α → Shape α
  | .hole, t => t
  | .left r c y, t => .fork r (plug c t) y
  | .right r x c, t => .fork r x (plug c t)

def outside {α : Type*} [DecidableEq α] : Context α → Finset α
  | .hole => ∅
  | .left _ c y => outside c ∪ leaves y
  | .right _ x c => leaves x ∪ outside c

/-- Retain either raw child order; no quotient or definitional reorientation
of the ordered Shape syntax is assumed. -/
def forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) : Shape α :=
  if forward then .fork r x y else .fork r y x

/-- Actual occupied-rank crossings, with the unique local NNI orientation.
The time-gap jump is accounted for separately; these events have unit cost.
An event contains no abstract assumption about how the MRCA rank changes. -/
inductive Crossing {α : Type*} [DecidableEq α] (a b : α) :
    Shape α → ℕ → Shape α → ℕ → Prop
  | rank (i : ℕ) (t : Shape α) (hat : lca a b t = some (i + 1))
      (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
        RootBelow i x ∧ RootBelow i y) :
      Crossing a b t (i + 1) (mapRanks (Equiv.swap i (i + 1)) t) i
  | nni (i : ℕ) (c : Context α) (x y z : Shape α)
      (ha : a ∈ leaves x) (hb : b ∈ leaves z)
      (hxz : Disjoint (leaves x) (leaves z))
      (hyz : Disjoint (leaves y) (leaves z))
      (haout : a ∉ outside c) (hbout : b ∉ outside c) :
      Crossing a b (plug c (.fork (i + 1) (.fork i x y) z)) (i + 1)
        (plug c (.fork (i + 1) (.fork i x z) y)) i
  | oriented (i : ℕ) (outer inner : Bool) (c : Context α) (x y z : Shape α)
      (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
      (hxz : Disjoint (leaves x) (leaves z))
      (hyz : Disjoint (leaves y) (leaves z))
      (haout : a ∉ outside c) (hbout : b ∉ outside c) :
      Crossing a b
        (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)) (i + 1)
        (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) i

inductive CrossingRun {α : Type*} [DecidableEq α] (a b : α) :
    Shape α → ℕ → Shape α → ℕ → ℕ → Prop
  | refl (t : Shape α) (j : ℕ) : CrossingRun a b t j t j 0
  | step {s t v : Shape α} {j k i c : ℕ} :
      Crossing a b s j t k → CrossingRun a b t k v i c →
      CrossingRun a b s j v i (c + 1)

end CompressedDCT

namespace CompressedDCT

/-- Source gap step: move exactly the initial occupied consecutive block. -/
def sourcePush (k : ℕ) (u : Profile) : Profile :=
  fun j => if ∀ i ≤ j, u i = k + i then u j + 1 else u j

end CompressedDCT

namespace CompressedDCT

def tailProfile (p : ℕ) (u : Profile) : Profile := fun j => u (p + j)

/-- Replace exactly the unprocessed suffix, preserving the fixed prefix and
all coordinates outside the finite raw-tree domain. -/
def splice (N p : ℕ) (u v : Profile) : Profile :=
  fun j => if p ≤ j ∧ j < N then v (j - p) else u j

def offsetRaised (N p r : ℕ) (u : Profile) : Profile :=
  splice N p u (raised r (tailProfile p u))

def downOne (i : ℕ) (u : Profile) : Profile := Function.update u i (u i - 1)

def downSteps (i : ℕ) : ℕ → Profile → Profile
  | 0, u => u
  | d + 1, u => downOne i (downSteps i d u)

abbrev State (α : Type*) := Profile × Shape α

/-- A source event script groups one absent-time interval, one monotone downward
interval, or one unchanged source topology operation. Topology functions are
shared verbatim: the compiler changes only how length moves are evaluated. -/
inductive Event (α : Type*)
  | gap : ℕ → ℕ → ℕ → Event α
  | lower : ℕ → ℕ → Event α
  | topology : (Shape α → Shape α) → Event α

def sourceApply {α : Type*} (N : ℕ) : Event α → State α → State α
  | .gap p k s, (u, t) => (splice N p u (sweep k s (tailProfile p u)), t)
  | .lower i r, (u, t) => (downSteps i (u i - r) u, t)
  | .topology f, (u, t) => (u, f t)

def compiledApply {α : Type*} (N : ℕ) : Event α → State α → State α
  | .gap p k s, (u, t) => (offsetRaised N p (k + s) u, t)
  | .lower i r, (u, t) => (Function.update u i r, t)
  | .topology f, (u, t) => (u, f t)

def sourceCost {α : Type*} (N : ℕ) : Event α → State α → ℕ
  | .gap p k s, (u, _) => sweepCharge (N - p) k s (tailProfile p u)
  | .lower i r, (u, _) => u i - r
  | .topology _, _ => 1

def compiledCost {α : Type*} (N : ℕ) : Event α → State α → ℕ
  | .gap p k s, (u, _) => ∑ j ∈ Finset.range (N - p),
      (raised (k + s) (tailProfile p u) j - tailProfile p u j)
  | .lower i r, (u, _) => u i - r
  | .topology _, _ => 1

def GoodEvent {α : Type*} (N : ℕ) : Event α → State α → Prop
  | .gap p k _, (u, _) => p ≤ N ∧ ∀ j, j < N - p → k + j ≤ u (p + j)
  | .lower i r, (u, _) => r ≤ u i
  | .topology _, _ => True

def runSource {α : Type*} (N : ℕ) : List (Event α) → State α → State α × ℕ
  | [], st => (st, 0)
  | e :: es, st =>
      let tail := runSource N es (sourceApply N e st)
      (tail.1, sourceCost N e st + tail.2)

def runCompiled {α : Type*} (N : ℕ) : List (Event α) → State α → State α × ℕ
  | [], st => (st, 0)
  | e :: es, st =>
      let tail := runCompiled N es (compiledApply N e st)
      (tail.1, compiledCost N e st + tail.2)

inductive SourceReady {α : Type*} (N : ℕ) : List (Event α) → State α → Prop
  | nil (st) : SourceReady N [] st
  | cons {e es st} : GoodEvent N e st →
      SourceReady N es (sourceApply N e st) → SourceReady N (e :: es) st

end CompressedDCT

/- Source module: CompressedDCT.Core -/
namespace CompressedDCT

/-- Stable clearing of one absent time acts coordinatewise. -/
theorem clear_raised (k : ℕ) (u : Profile) :
    clearOne k (raised k u) = raised (k + 1) u := by
  funext j
  unfold clearOne raised
  by_cases h : u j ≤ k + j
  · simp only [ite_true, max_eq_right h]
    have h' : u j ≤ k + 1 + j := by omega
    rw [max_eq_right h']
    omega
  · have h' : k + j < u j := by omega
    rw [max_eq_left (Nat.le_of_lt h')]
    rw [if_neg (by omega), max_eq_left (by omega)]

/-- Arbitrarily long empty intervals are handled by one max operation per node. -/
theorem sweep_raised (k s : ℕ) (u : Profile) :
    sweep k s (raised k u) = raised (k + s) u := by
  induction s with
  | zero => simp [sweep]
  | succ s ih =>
      simp only [sweep, ih, clear_raised]
      congr 1 <;> omega

/-- The initial raising is the identity when lower ranks are already clear. -/
theorem raised_eq_self {k N : ℕ} {u : Profile}
    (h : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → raised k u j = u j := by
  intro j hj
  exact max_eq_left (h j hj)

theorem raised_monotone (r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ raised r u j := le_max_left _ _

/-- Strict order of actual internal-node times is preserved. -/
theorem raised_clock_valid {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (r : ℕ) : ClockValid N (raised r u) := by
  constructor
  · intro j hj
    exact lt_of_lt_of_le (hu.1 j hj) (le_max_left _ _)
  · intro i j hij hj
    have h := hu.2 i j hij hj
    have hri : r + i < r + j := by omega
    exact max_lt_max h hri

/-- A cleared profile has exactly its occupied prefix at the next target gap. -/
theorem occupied_prefix {N k : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j)
    (spacing : ∀ i j, i ≤ j → j < N → u i + (j - i) ≤ u j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) (hat : u j = k + j) :
    u i = k + i := by
  have hi : i < N := by omega
  have h1 := lower i hi
  have h2 := spacing i j hij hj
  omega

/-- Every unit push contributes one for each moved internal node. -/
theorem clear_mass (N k : ℕ) (u : Profile) :
    mass N (clearOne k u) = mass N u + charge N k u := by
  unfold mass charge
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [clearOne]
  split_ifs <;> omega

/-- The source's unit-by-unit gap cost telescopes, with no numerical approximation. -/
theorem sweep_mass (N k s : ℕ) (u : Profile) :
    mass N (sweep k s u) = mass N u + sweepCharge N k s u := by
  induction s with
  | zero => simp [sweep, sweepCharge]
  | succ s ih =>
      simp only [sweep, sweepCharge, clear_mass, ih]
      omega

/-- The exact gap cost is the sum of the timestamp increments. -/
theorem raised_cost (N r : ℕ) (u : Profile) :
    (∑ j ∈ Finset.range N, (raised r u j - u j)) + mass N u =
      mass N (raised r u) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact Nat.sub_add_cancel (raised_monotone r u j)

/-- Finite-height inputs stay inside DCT_m during stable clearing. -/
theorem raised_height_bound {N m r : ℕ} {u : Profile}
    (hu : ∀ j, j < N → u j ≤ m)
    (room : r + N ≤ m + 1) :
    ∀ j, j < N → raised r u j ≤ m := by
  intro j hj
  apply max_le (hu j hj)
  omega

/-- Internal ranks faithfully carry actual raw rooted-tree timestamps. -/
theorem clock_gives_timed {α : Type*} {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (t : Shape α) (ht : Ranked N t) : Timed u t := by
  induction t with
  | leaf a => trivial
  | fork r a b iha ihb =>
      rcases ht with ⟨hr, ha, hb, hlt⟩
      refine ⟨hu.1 r hr, iha ha, ihb hb, ?_⟩
      intro q hq
      exact hu.2 q r (hlt q hq) hr

/-- Interpolating one node between two valid clock assignments stays valid. -/
theorem update_between {N i a b c : ℕ} {u : Profile}
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    ClockValid N (Function.update u i c) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j
      have h := ha.1 i hj
      simp only [Function.update_self] at h ⊢
      omega
    · simpa [Function.update, e] using ha.1 j hj
  · intro j k hjk hk
    by_cases ej : j = i
    · subst j
      have ek : k ≠ i := by omega
      have h := hb.2 i k hjk hk
      simp only [Function.update_self, Function.update_of_ne ek] at h ⊢
      omega
    · by_cases ek : k = i
      · subst k
        have h := ha.2 j i hjk hk
        simp only [Function.update_self, Function.update_of_ne ej] at h ⊢
        omega
      · simpa [Function.update, ej, ek] using ha.2 j k hjk hk

/-- One arbitrarily long legal upward block expands to exactly d unit moves. -/
theorem length_block_up {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i a) (Function.update u i (a + d)) d := by
  induction d with
  | zero => simpa using ClockPath.refl (N := N) (Function.update u i a)
  | succ d ih =>
      have hm : ClockValid N (Function.update u i (a + d)) :=
        update_between ha hb (by omega) (by omega)
      apply ClockPath.snoc (ih hm)
      refine ⟨hm, hb, i, hi, Or.inl ?_⟩
      funext j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self]
        omega
      · simp [Function.update, e]

/-- Reverse a valid clock path, preserving its length. -/
theorem clock_path_reverse {N k : ℕ} {u v : Profile}
    (h : ClockPath N u v k) : ClockPath N v u k := by
  have append : ∀ {a b c : Profile} {p q : ℕ},
      ClockPath N a b p → ClockPath N b c q → ClockPath N a c (p + q) := by
    intro a b c p q hp hq
    induction hq with
    | refl => simpa using hp
    | snoc hq hs ih => simpa [Nat.add_assoc] using ClockPath.snoc ih hs
  induction h with
  | refl => exact ClockPath.refl _
  | @snoc v w k h hs ih =>
      rcases hs with ⟨hv, hw, i, hi, hc⟩
      have reverse : ClockStep N w v := ⟨hw, hv, i, hi, hc.symm⟩
      have first : ClockPath N w v 1 := ClockPath.snoc (ClockPath.refl w) reverse
      simpa [Nat.add_comm] using append first ih

/-- Lowering across an empty interval has an exact legal unit-move expansion. -/
theorem length_block_down {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i (a + d)) (Function.update u i a) d :=
  clock_path_reverse (length_block_up hi ha hb)

/-- Two child-clade representatives identify every common ancestor exactly. -/
theorem two_representatives {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (lam : Laminar F)
    {A B D : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F)
    (hab : Disjoint A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (a ∈ D ∧ b ∈ D) ↔ A ∪ B ⊆ D := by
  constructor
  · rintro ⟨haD, hbD⟩
    have hAD : A ⊆ D := by
      rcases lam A hA D hD with h | h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hab) (h hbD) hb)
      · exact False.elim ((Finset.disjoint_left.mp h) ha haD)
    have hBD : B ⊆ D := by
      rcases lam B hB D hD with h | h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hab) ha (h haD))
      · exact False.elim ((Finset.disjoint_left.mp h) hb hbD)
    exact Finset.union_subset hAD hBD
  · intro h
    exact ⟨h (Finset.mem_union_left _ ha), h (Finset.mem_union_right _ hb)⟩

/-- Crossing an occupied rank decreases the active MRCA rank by one. -/
theorem crossing_bound (i j : ℕ) (h : i < j) :
    j - 1 - i < j - i := by omega

/-- A strict descent can cross each unprocessed occupied rank at most once. -/
theorem descent_length_bound {N i : ℕ} {xs : List ℕ}
    (h : DescentRanks N i xs) : xs.length ≤ N - (i + 1) := by
  have hn : xs.Nodup := h.1.imp (by intro a b hlt; omega)
  have hs : xs.toFinset ⊆ Finset.Ico (i + 1) N := by
    intro j hj
    have hj' := h.2 j (List.mem_toFinset.mp hj)
    simp only [Finset.mem_Ico]
    omega
  have hc := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup hn] using hc

/-- A compact phase needs at most the stated number of blocks. -/
theorem phase_block_bound {N i up down cross : ℕ}
    (hi : i < N) (hu : up ≤ N - i)
    (hc : cross ≤ N - (i + 1)) (hd : down ≤ cross + 1) :
    up + down + cross ≤ phaseBudget N i := by
  unfold phaseBudget
  omega

/-- Quadratic bound for all phases, without a dependence on clock height. -/
theorem total_block_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, phaseBudget N i) ≤ 2 * N ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h : (∑ i ∈ Finset.range (N + 1), phaseBudget (N + 1) i) =
          (∑ i ∈ Finset.range N, phaseBudget N i) + 3 * N + 2 := by
        rw [Finset.sum_range_succ]
        have hs : (∑ i ∈ Finset.range N, phaseBudget (N + 1) i) =
            (∑ i ∈ Finset.range N, phaseBudget N i) + 3 * N := by
          calc
            _ = ∑ i ∈ Finset.range N, (phaseBudget N i + 3) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_range.mp hi
              unfold phaseBudget
              omega
            _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
        rw [hs]
        simp [phaseBudget]
      rw [h]
      nlinarith

end CompressedDCT

/- Source module: CompressedDCT.Topology -/
namespace CompressedDCT

/-- Relabelling ranks cannot change a leaf cluster. -/
theorem leaves_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ) (t : Shape α) :
    leaves (mapRanks f t) = leaves t := by
  induction t with
  | leaf a => rfl
  | fork r x y ihx ihy => simp [mapRanks, leaves, ihx, ihy]

/-- The two-leaf MRCA is equivariant under every rank relabelling. -/
theorem lca_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ)
    (a b : α) (t : Shape α) :
    lca a b (mapRanks f t) = Option.map f (lca a b t) := by
  induction t with
  | leaf z => rfl
  | fork r x y ihx ihy =>
      simp only [mapRanks, lca, leaves_mapRanks]
      split_ifs <;> simp [ihx, ihy]

/-- A rank exchange with the predecessor lowers the actual MRCA rank by one. -/
theorem rank_crossing_lca {α : Type*} [DecidableEq α]
    {i : ℕ} {a b : α} {t : Shape α} (h : lca a b t = some (i + 1)) :
    lca a b (mapRanks (Equiv.swap i (i + 1)) t) = some i := by
  rw [lca_mapRanks, h]
  simp

/-- Adjacent NNI retains the exact multisets of internal ranks and leaves. -/
theorem nni_bags {α : Type*} (i : ℕ) (x y z : Shape α) :
    rankBag (.fork (i + 1) (.fork i x y) z) =
      rankBag (.fork (i + 1) (.fork i x z) y) ∧
    leafBag (.fork (i + 1) (.fork i x y) z) =
      leafBag (.fork (i + 1) (.fork i x z) y) := by
  constructor <;> simp [rankBag, leafBag, add_assoc, add_comm, add_left_comm]

/-- Uniqueness of both vertex ranks and taxon labels is preserved by NNI. -/
theorem nni_unique {α : Type*} (i : ℕ) (x y z : Shape α)
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    Unique (.fork (i + 1) (.fork i x z) y) := by
  rcases nni_bags i x y z with ⟨hr, hl⟩
  unfold Unique at h ⊢
  rw [← hr, ← hl]
  exact h

/-- The adjacent-rank condition makes the swapped subtree young enough. -/
theorem nni_ranked {α : Type*} {N i : ℕ} {x y z : Shape α}
    (h : Ranked N (.fork (i + 1) (.fork i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (.fork (i + 1) (.fork i x z) y) := by
  rcases h with ⟨hip, hxy, hz, hall⟩
  rcases hxy with ⟨hi, hx, hy, hlow⟩
  refine ⟨hip, ⟨hi, hx, hz, ?_⟩, hy, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hqx | hqz
    · exact hlow q (Finset.mem_union_left _ hqx)
    · have hq' := hall q (Finset.mem_union_right _ hqz)
      have hne : q ≠ i := by intro e; subst q; exact notin hqz
      omega
  · intro q hq
    rcases Finset.mem_union.mp hq with hqxz | hqy
    · simp only [ranks, Finset.mem_insert, Finset.mem_union] at hqxz
      rcases hqxz with rfl | hqx | hqz
      · omega
      · have hh := hlow q (Finset.mem_union_left _ hqx)
        omega
      · exact hall q (Finset.mem_union_right _ hqz)
    · have hh := hlow q (Finset.mem_union_right _ hqy)
      omega

/-- The actual local NNI lowers the two-representative MRCA from i+1 to i. -/
theorem nni_crossing_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (.fork (i + 1) (.fork i x y) z) = some (i + 1) ∧
    lca a b (.fork (i + 1) (.fork i x z) y) = some i := by
  have hbx : b ∉ leaves x := fun h => Finset.disjoint_left.mp hxz h hb
  have hby : b ∉ leaves y := fun h => Finset.disjoint_left.mp hyz h hb
  have haz : a ∉ leaves z := fun h => Finset.disjoint_left.mp hxz ha h
  constructor <;> simp [lca, leaves, ha, hb, hbx, hby, haz]

/-- Every already-fixed subtree lies below the crossed rank and survives NNI. -/
theorem nni_preserves_lower_subtree {α : Type*} {i : ℕ}
    {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (.fork (i + 1) (.fork i x y) z)) :
    Subtree s (.fork (i + 1) (.fork i x z) y) := by
  cases h with
  | here => simp [RootBelow] at small
  | left h =>
      cases h with
      | here => simp [RootBelow] at small
      | left h => exact Subtree.left (Subtree.left h)
      | right h => exact Subtree.right h
  | right h => exact Subtree.left (Subtree.right h)

/-- A fixed subtree is carried into the relabelled tree. -/
theorem subtree_mapRanks {α : Type*} (f : ℕ → ℕ) {s t : Shape α}
    (h : Subtree s t) : Subtree (mapRanks f s) (mapRanks f t) := by
  induction h with
  | here => exact Subtree.here
  | left h ih => exact Subtree.left ih
  | right h ih => exact Subtree.right ih

/-- A relabelling that fixes every internal rank fixes the raw subtree. -/
theorem mapRanks_fixed {α : Type*} (f : ℕ → ℕ) (t : Shape α)
    (h : ∀ q ∈ ranks t, f q = q) : mapRanks f t = t := by
  induction t with
  | leaf a => rfl
  | fork r x y ihx ihy =>
      have hr : f r = r := h r (by simp [ranks])
      have hx : mapRanks f x = x := ihx (by
        intro q hq
        apply h q
        simp only [ranks, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl hq))
      have hy : mapRanks f y = y := ihy (by
        intro q hq
        apply h q
        simp only [ranks, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr hq))
      simp [mapRanks, hr, hx, hy]

/-- A rank crossing preserves every fixed subtree below its predecessor. -/
theorem rank_preserves_lower_subtree {α : Type*} {i : ℕ} {s t : Shape α}
    (small : ∀ q ∈ ranks s, q < i) (h : Subtree s t) :
    Subtree s (mapRanks (Equiv.swap i (i + 1)) t) := by
  have hs : mapRanks (Equiv.swap i (i + 1)) s = s := by
    apply mapRanks_fixed
    intro q hq
    have hlt := small q hq
    have hqi : q ≠ i := by omega
    have hqip : q ≠ i + 1 := by omega
    simp [Equiv.swap_apply_def, hqi, hqip]
  simpa [hs] using subtree_mapRanks (Equiv.swap i (i + 1)) h

theorem leaves_forkWith {α : Type*} [DecidableEq α]
    (forward : Bool) (r : ℕ) (x y : Shape α) :
    leaves (forkWith forward r x y) = leaves x ∪ leaves y := by
  cases forward <;> simp [forkWith, leaves, Finset.union_comm]

theorem ranks_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    ranks (forkWith forward r x y) = insert r (ranks x ∪ ranks y) := by
  cases forward <;> simp [forkWith, ranks, Finset.union_comm]

theorem rankBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    rankBag (forkWith forward r x y) = {r} + rankBag x + rankBag y := by
  cases forward <;> simp [forkWith, rankBag, add_assoc, add_comm, add_left_comm]

theorem leafBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    leafBag (forkWith forward r x y) = leafBag x + leafBag y := by
  cases forward <;> simp [forkWith, leafBag, add_comm]

theorem lca_comm {α : Type*} [DecidableEq α] (a b : α) (t : Shape α) :
    lca a b t = lca b a t := by
  induction t with
  | leaf z => rfl
  | fork r x y ihx ihy => simp only [lca, and_comm, ihx, ihy]

/-- All four raw outer/inner child orders have the stated local MRCA change. -/
theorem nni_oriented_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  have hbx : b ∉ leaves x := fun h => Finset.disjoint_left.mp hxz h hb
  have hby : b ∉ leaves y := fun h => Finset.disjoint_left.mp hyz h hb
  have haz : a ∉ leaves z := fun h => Finset.disjoint_left.mp hxz ha h
  cases outer <;> cases inner <;>
    simp [forkWith, lca, leaves, ha, hb, hbx, hby, haz]

/-- Representative direction is independent of either raw child order. -/
theorem nni_oriented_pair_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact nni_oriented_lca i outer inner x y z ha hb hxz hyz
  · rcases nni_oriented_lca i outer inner x y z hb ha hxz hyz with ⟨h0, h1⟩
    exact ⟨(lca_comm a b _).trans h0, (lca_comm a b _).trans h1⟩

end CompressedDCT

/- Source module: CompressedDCT.GapPaths -/
namespace CompressedDCT

theorem clock_path_append {N p q : ℕ} {u v w : Profile}
    (hp : ClockPath N u v p) (hq : ClockPath N v w q) :
    ClockPath N u w (p + q) := by
  induction hq with
  | refl => simpa using hp
  | snoc hq hs ih => simpa [Nat.add_assoc] using ClockPath.snoc ih hs

/-- Every intermediate high-to-low update is itself a valid raw-tree clock. -/
theorem suffix_clock_valid {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (k : ℕ) :
    ClockValid N (suffix N k u v) := by
  constructor
  · intro j hj
    by_cases hkj : k ≤ j
    · simpa [suffix, hkj, hj] using hv.1 j hj
    · simpa [suffix, hkj, hj] using hu.1 j hj
  · intro i j hij hj
    have hi : i < N := by omega
    by_cases hki : k ≤ i
    · have hkj : k ≤ j := by omega
      simpa [suffix, hki, hkj, hi, hj] using hv.2 i j hij hj
    · by_cases hkj : k ≤ j
      · have h := lt_of_lt_of_le (hu.2 i j hij hj) (inc j hj)
        simpa [suffix, hki, hkj, hi, hj] using h
      · simpa [suffix, hki, hkj, hi, hj] using hu.2 i j hij hj

/-- Each high-to-low gap block has exactly the required unit expansion. -/
theorem suffix_block {N k : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (hk : k < N) :
    ClockPath N (suffix N (k + 1) u v) (suffix N k u v) (v k - u k) := by
  let w := suffix N (k + 1) u v
  have hstart : Function.update w k (u k) = w := by
    funext j
    by_cases e : j = k
    · subst j
      simp [w, suffix]
    · simp [Function.update, e]
  have hfinish : Function.update w k (u k + (v k - u k)) = suffix N k u v := by
    funext j
    by_cases e : j = k
    · subst j
      simp [suffix, hk, Nat.add_sub_of_le (inc k hk)]
    · have iff : (k < j ∧ j < N) ↔ (k ≤ j ∧ j < N) := by omega
      simp [w, suffix, Function.update, e, iff]
  have ha : ClockValid N (Function.update w k (u k)) := by
    rw [hstart]
    exact suffix_clock_valid hu hv inc (k + 1)
  have hb : ClockValid N (Function.update w k (u k + (v k - u k))) := by
    rw [hfinish]
    exact suffix_clock_valid hu hv inc k
  simpa [hstart, hfinish] using length_block_up hk ha hb

/-- The stable push on a full arbitrary-size tree has a legal path of exact L1 cost. -/
theorem suffix_path {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) :
    ClockPath N u (suffix N 0 u v)
      (∑ j ∈ Finset.range N, (v j - u j)) := by
  have h : ∀ k, k ≤ N →
      ClockPath N (suffix N k u v) (suffix N 0 u v)
        (∑ j ∈ Finset.range k, (v j - u j)) := by
    intro k
    induction k with
    | zero => intro hk; simpa using ClockPath.refl (N := N) (suffix N 0 u v)
    | succ k ih =>
        intro hk
        have hk' : k < N := by omega
        have p := suffix_block hu hv inc hk'
        have q := ih (by omega)
        have pq := clock_path_append p q
        simpa [Finset.sum_range_succ, Nat.add_comm] using pq
  have hstart : suffix N N u v = u := by
    funext j
    simp only [suffix]
    rw [if_neg (by omega)]
  simpa [hstart] using h N (le_refl N)

/-- Gap compression preserves the source's endpoint and its exact unit cost,
and constructs an honest path of raw-tree clock changes. -/
theorem gap_compression {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (k s : ℕ) :
    sweep k s (raised k u) = raised (k + s) u ∧
    sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) ∧
    ClockPath N (raised k u)
      (suffix N 0 (raised k u) (raised (k + s) u))
      (sweepCharge N k s (raised k u)) := by
  have hstate := sweep_raised k s u
  have inc : ∀ j, j < N → raised k u j ≤ raised (k + s) u j := by
    intro j hj
    unfold raised
    exact max_le_max (le_refl _) (by omega)
  have hmass := sweep_mass N k s (raised k u)
  rw [hstate] at hmass
  have hdiff : (∑ j ∈ Finset.range N,
      (raised (k + s) u j - raised k u j)) + mass N (raised k u) =
      mass N (raised (k + s) u) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (inc j (Finset.mem_range.mp hj))
  have hcost : sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) := by omega
  refine ⟨hstate, hcost, ?_⟩
  rw [hcost]
  exact suffix_path (raised_clock_valid hu k) (raised_clock_valid hu (k + s)) inc

/-- Raw-tree legality is inherited at every vertex of every clock path. -/
theorem clock_path_timed_end {α : Type*} {N k : ℕ} {u v : Profile}
    (p : ClockPath N u v k) (hu : ClockValid N u)
    (t : Shape α) (ht : Ranked N t) : Timed v t := by
  cases p with
  | refl => exact clock_gives_timed hu t ht
  | snoc p h => exact clock_gives_timed h.2.1 t ht

end CompressedDCT

/- Source module: CompressedDCT.Runs -/
namespace CompressedDCT

theorem leaves_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α) :
    leaves (plug c t) = leaves t ∪ outside c := by
  induction c with
  | hole => simp [plug, outside]
  | left r c y ih => simp [plug, outside, leaves, ih, Finset.union_assoc]
  | right r x c ih =>
      simp [plug, outside, leaves, ih, Finset.union_assoc,
        Finset.union_comm, Finset.union_left_comm]

/-- Local MRCA statements lift to the full raw tree around the changed edge. -/
theorem lca_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α)
    {a b : α} (ha : a ∈ leaves t) (hb : b ∈ leaves t)
    (hao : a ∉ outside c) (hbo : b ∉ outside c) :
    lca a b (plug c t) = lca a b t := by
  induction c with
  | hole => rfl
  | left r c y ih =>
      have ha' : a ∈ leaves (plug c t) := by simp [leaves_plug, ha]
      have hb' : b ∈ leaves (plug c t) := by simp [leaves_plug, hb]
      have hao' : a ∉ outside c := by
        intro h; apply hao; exact Finset.mem_union_left _ h
      have hbo' : b ∉ outside c := by
        intro h; apply hbo; exact Finset.mem_union_left _ h
      simp only [plug, lca, if_pos (And.intro ha' hb')]
      exact ih hao' hbo'
  | right r x c ih =>
      have hax : a ∉ leaves x := by
        intro h; apply hao; exact Finset.mem_union_left _ h
      have ha' : a ∈ leaves (plug c t) := by simp [leaves_plug, ha]
      have hb' : b ∈ leaves (plug c t) := by simp [leaves_plug, hb]
      have hao' : a ∉ outside c := by
        intro h; apply hao; exact Finset.mem_union_right _ h
      have hbo' : b ∉ outside c := by
        intro h; apply hbo; exact Finset.mem_union_right _ h
      simp only [plug, lca, if_neg (by tauto : ¬(a ∈ leaves x ∧ b ∈ leaves x)),
        if_pos (And.intro ha' hb')]
      exact ih hao' hbo'

/-- Every actual crossing, at any depth of a raw tree, drops the MRCA rank by one. -/
theorem crossing_actual {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j k : ℕ} (h : Crossing a b s j t k) :
    j = k + 1 ∧ lca a b s = some j ∧ lca a b t = some k := by
  cases h with
  | rank i t hat noedge => exact ⟨rfl, hat, rank_crossing_lca hat⟩
  | nni _ c x y z ha hb hxz hyz hao hbo =>
      have hlocal := nni_crossing_lca k x y z ha hb hxz hyz
      have ha0 : a ∈ leaves (.fork (k + 1) (.fork k x y) z) := by simp [leaves, ha]
      have hb0 : b ∈ leaves (.fork (k + 1) (.fork k x y) z) := by simp [leaves, hb]
      have ha1 : a ∈ leaves (.fork (k + 1) (.fork k x z) y) := by simp [leaves, ha]
      have hb1 : b ∈ leaves (.fork (k + 1) (.fork k x z) y) := by simp [leaves, hb]
      exact ⟨rfl, (lca_plug c _ ha0 hb0 hao hbo).trans hlocal.1,
        (lca_plug c _ ha1 hb1 hao hbo).trans hlocal.2⟩
  | oriented _ outer inner c x y z pair hxz hyz hao hbo =>
      have hlocal := nni_oriented_pair_lca k outer inner x y z pair hxz hyz
      have ha0 : a ∈ leaves (forkWith outer (k + 1) (forkWith inner k x y) z) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ha
      have hb0 : b ∈ leaves (forkWith outer (k + 1) (forkWith inner k x y) z) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inr hb
        · exact Or.inl (Or.inl hb)
      have ha1 : a ∈ leaves (forkWith outer (k + 1) (forkWith inner k x z) y) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ha)
      have hb1 : b ∈ leaves (forkWith outer (k + 1) (forkWith inner k x z) y) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl hb)
      exact ⟨rfl, (lca_plug c _ ha0 hb0 hao hbo).trans hlocal.1,
        (lca_plug c _ ha1 hb1 hao hbo).trans hlocal.2⟩

/-- The crossing count is derived from raw topology updates, not assumed. -/
theorem crossing_run_count {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j i c : ℕ} (h : CrossingRun a b s j t i c) :
    j = i + c := by
  induction h with
  | refl => omega
  | step he hr ih =>
      have hh := (crossing_actual he).1
      omega

/-- At most N-1-i events occur in phase i on a tree with N internal nodes. -/
theorem actual_crossing_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N) :
    c ≤ N - (i + 1) := by
  have hc := crossing_run_count h
  omega

/-- A gap jump followed by its occupied-rank crossing has exact MRCA-time cost. -/
theorem pull_event_cost {lo hi : ℕ} (h : lo < hi) :
    (hi - (lo + 1)) + 1 = hi - lo := by omega

/-- The full phase bound follows for an actual raw-tree crossing run. -/
theorem actual_phase_block_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c up down : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N)
    (hu : up ≤ N - i) (hd : down ≤ c + 1) :
    up + down + c ≤ phaseBudget N i := by
  have hc := actual_crossing_bound h hj
  have hij := crossing_run_count h
  exact phase_block_bound (by omega) hu hc hd

end CompressedDCT

/- Source module: CompressedDCT.SourceBridge -/
namespace CompressedDCT

/-- Strict integer ordering gives a quantitative spacing bound. -/
theorem clock_spacing {N : ℕ} {u : Profile} (hu : ClockValid N u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    u i + (j - i) ≤ u j := by
  have h : ∀ d, i + d < N → u i + d ≤ u (i + d) := by
    intro d
    induction d with
    | zero => intro h; simp
    | succ d ih =>
        intro hlast
        have hprev : i + d < N := by omega
        have h1 := ih hprev
        have h2 := hu.2 (i + d) (i + (d + 1)) (by omega) hlast
        omega
  have eq : i + (j - i) = j := by omega
  simpa only [eq] using h (j - i) (by omega)

/-- The coordinate formula is exactly the source's consecutive-block push. -/
theorem source_push_eq {N k : ℕ} {u : Profile} (hu : ClockValid N u)
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sourcePush k u j = clearOne k u j := by
  intro j hj
  have iff : (∀ i ≤ j, u i = k + i) ↔ u j = k + j := by
    constructor
    · intro h; exact h j (le_refl j)
    · intro h i hij
      exact occupied_prefix lower (fun i j hij hj => clock_spacing hu hij hj) hij hj h
  simp only [sourcePush, clearOne, iff]

/-- A valid source profile always begins above its zero-based internal rank. -/
theorem clock_baseline {N : ℕ} {u : Profile} (hu : ClockValid N u) :
    ∀ j, j < N → j + 1 ≤ u j := by
  intro j hj
  have hN : 0 < N := by omega
  have h0 := hu.1 0 hN
  have hs := clock_spacing hu (Nat.zero_le j) hj
  omega

/-- Every remaining target rank fits under the supplied height bound. -/
theorem target_room {N : ℕ} {r : Profile} (hr : ClockValid N r)
    {m i : ℕ} (hi : i < N) (top : ∀ j, j < N → r j ≤ m) :
    r i + (N - i) ≤ m + 1 := by
  have hlast : N - 1 < N := by omega
  have hile : i ≤ N - 1 := by omega
  have hs := clock_spacing hr hile hlast
  have hm := top (N - 1) hlast
  omega

/-- Once the input profile is already clear below k, no artificial initial
raising changes any internal node of the raw input tree. -/
theorem sweep_on_domain {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sweep k s u j = raised (k + s) u j := by
  have hlocal : ∀ {a b : Profile}, (∀ j, j < N → a j = b j) →
      ∀ q j, j < N → sweep k q a j = sweep k q b j := by
    intro a b hab q
    induction q with
    | zero => intro j hj; exact hab j hj
    | succ q ih =>
        intro j hj
        simp only [sweep, clearOne, ih j hj]
  intro j hj
  have heq : ∀ j, j < N → u j = raised k u j := by
    intro l hl
    exact (raised_eq_self lower l hl).symm
  calc
    sweep k s u j = sweep k s (raised k u) j := hlocal heq s j hj
    _ = raised (k + s) u j := congrFun (sweep_raised k s u) j

end CompressedDCT

/- Source module: CompressedDCT.Assembly -/
namespace CompressedDCT

/-- Exact endpoint of repeated unit decrements on a specified raw-tree vertex. -/
theorem down_steps_closed (i d : ℕ) (u : Profile) :
    downSteps i d u = Function.update u i (u i - d) := by
  induction d with
  | zero =>
      funext j
      by_cases e : j = i
      · subst j; simp [downSteps]
      · simp [downSteps, Function.update, e]
  | succ d ih =>
      rw [downSteps, downOne, ih]
      funext j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self]
        omega
      · simp [Function.update, e]

/-- The source cost of an arbitrary valid gap start equals the closed formula. -/
theorem general_gap_cost {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    sweepCharge N k s u =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - u j) := by
  have hs := sweep_mass N k s u
  have heq : mass N (sweep k s u) = mass N (raised (k + s) u) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro j hj
    exact sweep_on_domain lower j (Finset.mem_range.mp hj)
  rw [heq] at hs
  have hd := raised_cost N (k + s) u
  omega

/-- One compilation step preserves the complete raw state and exact source cost. -/
theorem compile_event {α : Type*} (N : ℕ) (e : Event α) (st : State α)
    (ready : GoodEvent N e st) :
    sourceApply N e st = compiledApply N e st ∧
      sourceCost N e st = compiledCost N e st := by
  rcases st with ⟨u, t⟩
  cases e with
  | gap p k s =>
      constructor
      · apply Prod.ext
        · funext j
          by_cases hj : p ≤ j ∧ j < N
          · have hlocal := sweep_on_domain (N := N - p) (s := s)
              (u := tailProfile p u) ready.2 (j - p) (by omega)
            simpa only [sourceApply, compiledApply, offsetRaised, splice,
              if_pos hj] using hlocal
          · simp [sourceApply, compiledApply, offsetRaised, splice, hj]
        · rfl
      · exact general_gap_cost ready.2
  | lower i r =>
      constructor
      · simp only [sourceApply, compiledApply, down_steps_closed]
        congr 2
        have h : r ≤ u i := ready
        omega
      · rfl
  | topology f => exact ⟨rfl, rfl⟩

/-- Combined phase/event assembly: the compiled algorithm has exactly the
source final raw tree, every final timestamp, and the same accumulated length.
Only elementary source preconditions occur; output equality is not assumed. -/
theorem compiled_script_exact {α : Type*} {N : ℕ}
    {es : List (Event α)} {st : State α} (ready : SourceReady N es st) :
    runCompiled N es st = runSource N es st := by
  induction ready with
  | nil st => rfl
  | @cons e es st he hr ih =>
      have h := compile_event N e st he
      simp only [runCompiled, runSource]
      rw [← h.1, ih, ← h.2]

/-- The published source shortestness conclusion transfers to the compiled
complete script. The sole distance premise is exactly the cited source theorem. -/
theorem compiled_distance_transfer {α : Type*} {N d : ℕ}
    {es : List (Event α)} {st goal : State α}
    (ready : SourceReady N es st)
    (source_theorem : runSource N es st = (goal, d)) :
    runCompiled N es st = (goal, d) := by
  rw [compiled_script_exact ready, source_theorem]

end CompressedDCT

/- Source module: CompressedDCT.Validity -/
/-! Legality of the raw topology operations in the full enclosing tree.
The rank-swap certificate says precisely that a vertex of rank i+1 has no
child of rank i: under Ranked, its two children must then have roots below i.
No theorem here assumes validity of the output tree. -/
namespace CompressedDCT

theorem ranks_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    ranks (mapRanks f t) = (ranks t).image f := by
  induction t with
  | leaf a => simp [mapRanks, ranks]
  | fork r x y ihx ihy =>
      simp [mapRanks, ranks, ihx, ihy, Finset.image_union]

theorem bags_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    rankBag (mapRanks f t) = (rankBag t).map f ∧
    leafBag (mapRanks f t) = leafBag t := by
  induction t with
  | leaf a => simp [mapRanks, rankBag, leafBag]
  | fork r x y ihx ihy =>
      simp [mapRanks, rankBag, leafBag, ihx.1, ihx.2, ihy.1, ihy.2,
        Multiset.map_add]

theorem unique_mapRanks {α : Type*} (f : ℕ → ℕ)
    (hf : Function.Injective f) (t : Shape α) (h : Unique t) :
    Unique (mapRanks f t) := by
  rcases bags_mapRanks f t with ⟨hr, hl⟩
  change (rankBag (mapRanks f t)).Nodup ∧ (leafBag (mapRanks f t)).Nodup
  rw [hr, hl]
  exact ⟨h.1.map hf, h.2⟩

theorem ranked_subtree {α : Type*} {N : ℕ} {s t : Shape α}
    (h : Subtree s t) (ht : Ranked N t) : Ranked N s := by
  revert ht
  induction h with
  | here => intro ht; exact ht
  | left h ih => intro ht; exact ih ht.2.1
  | right h ih => intro ht; exact ih ht.2.2.1

theorem ranks_below_root {α : Type*} {N i : ℕ} (t : Shape α)
    (ht : Ranked N t) (small : RootBelow i t) :
    ∀ q ∈ ranks t, q < i := by
  cases t with
  | leaf a => simp [ranks]
  | fork r x y =>
      intro q hq
      simp only [ranks, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact small
      · exact lt_trans (ht.2.2.2 q hq) small

theorem ranked_mapRanks {α : Type*} {N : ℕ} (f : ℕ → ℕ)
    (bound : ∀ q, q < N → f q < N) (t : Shape α)
    (ht : Ranked N t)
    (order : ∀ r x y, Subtree (.fork r x y) t →
      ∀ q ∈ ranks x ∪ ranks y, f q < f r) :
    Ranked N (mapRanks f t) := by
  revert ht order
  induction t with
  | leaf a => intro ht order; trivial
  | fork r x y ihx ihy =>
      intro ht order
      rcases ht with ⟨hr, hx, hy, hlow⟩
      refine ⟨bound r hr, ihx hx ?_, ihy hy ?_, ?_⟩
      · intro s a b hs q hq
        exact order s a b (Subtree.left hs) q hq
      · intro s a b hs q hq
        exact order s a b (Subtree.right hs) q hq
      · intro q hq
        rw [ranks_mapRanks, ranks_mapRanks, ← Finset.image_union] at hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact order r x y Subtree.here p hp

theorem swap_bound {N i q : ℕ} (hi : i + 1 < N) (hq : q < N) :
    Equiv.swap i (i + 1) q < N := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem swap_strict {i q r : ℕ} (hqr : q < r)
    (excluded : ¬(q = i ∧ r = i + 1)) :
    Equiv.swap i (i + 1) q < Equiv.swap i (i + 1) r := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The predecessor need only be checked against the two immediate children.
This condition is forced when the two consecutive ranks are unrelated. -/
theorem rank_swap_ranked {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    Ranked N (mapRanks (Equiv.swap i (i + 1)) t) := by
  apply ranked_mapRanks _ (fun q hq => swap_bound hi hq) t ht
  intro r x y hs q hq
  have hr := ranked_subtree hs ht
  apply swap_strict (hr.2.2.2 q hq)
  rintro ⟨eq_q, eq_r⟩
  subst q
  subst r
  rcases noedge x y hs with ⟨hx, hy⟩
  rcases Finset.mem_union.mp hq with hqx | hqy
  · have hbad := ranks_below_root x hr.2.1 hx i hqx
    omega
  · have hbad := ranks_below_root y hr.2.2.1 hy i hqy
    omega

/-- An immediate-parent test supplies the certificate used by rank swapping.
There is no separate ancestry oracle or unproved order-preservation premise. -/
theorem no_child_rank_certificate {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t)
    (nochild : ∀ x y z,
      ¬Subtree (.fork (i + 1) (.fork i x y) z) t ∧
      ¬Subtree (.fork (i + 1) z (.fork i x y)) t) :
    ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y := by
  intro x y hs
  have hr := ranked_subtree hs ht
  constructor
  · cases x with
    | leaf a => trivial
    | fork r a b =>
        have hlt := hr.2.2.2 r (Finset.mem_union_left _ (by simp [ranks]))
        have hne : r ≠ i := by
          intro heq
          subst r
          exact (nochild a b y).1 hs
        change r < i
        omega
  · cases y with
    | leaf a => trivial
    | fork r a b =>
        have hlt := hr.2.2.2 r (Finset.mem_union_right _ (by simp [ranks]))
        have hne : r ≠ i := by
          intro heq
          subst r
          exact (nochild a b x).2 hs
        change r < i
        omega

/-- An unrelated adjacent rank swap preserves the complete raw-tree validity
predicate, including all ranks, all taxa, and the current clock. -/
theorem rank_swap_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t) := by
  refine ⟨rank_swap_ranked h.1 hi noedge,
    unique_mapRanks _ (Equiv.swap i (i + 1)).injective t h.2.1, ?_, h.2.2.2⟩
  rw [ranks_mapRanks, h.2.2.1]
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    exact Finset.mem_range.mpr (swap_bound hi (Finset.mem_range.mp hr))
  · intro hq
    refine Finset.mem_image.mpr ⟨Equiv.swap i (i + 1) q, ?_, ?_⟩
    · exact Finset.mem_range.mpr (swap_bound hi (Finset.mem_range.mp hq))
    · simp

theorem rank_swap_event {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y)
    (unit : u (i + 1) = u i + 1) :
    TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t) :=
  TopologyEvent.rank i t h (rank_swap_dct_valid h hi noedge) unit

theorem mem_rankBag {α : Type*} (q : ℕ) (t : Shape α) :
    q ∈ rankBag t ↔ q ∈ ranks t := by
  induction t with
  | leaf a => simp [rankBag, ranks]
  | fork r x y ihx ihy => simp [rankBag, ranks, ihx, ihy, or_assoc]

theorem unique_children {α : Type*} {r : ℕ} {x y : Shape α}
    (h : Unique (.fork r x y)) : Unique x ∧ Unique y := by
  have hr := h.1
  have hl := h.2
  simp only [rankBag] at hr
  simp only [leafBag] at hl
  have hrxy := Multiset.nodup_add.mp hr
  have hrx := (Multiset.nodup_add.mp hrxy.1).2.1
  have hry := hrxy.2.1
  have hlxy := Multiset.nodup_add.mp hl
  exact ⟨⟨hrx, hlxy.1⟩, ⟨hry, hlxy.2.1⟩⟩

/-- The rank uniqueness already required by DCT excludes the crossed rank
from the opposite subtree; it is not an extra NNI assumption. -/
theorem nni_rank_absent {α : Type*} {i : ℕ} {x y z : Shape α}
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    i ∉ ranks z := by
  have hr := h.1
  change (({i + 1} + rankBag (.fork i x y)) + rankBag z).Nodup at hr
  have hd := (Multiset.nodup_add.mp hr).2.2
  intro hz
  have hi : i ∈ ({i + 1} : Multiset ℕ) + rankBag (.fork i x y) := by
    simp [rankBag]
  exact Multiset.disjoint_left.mp hd hi ((mem_rankBag i z).mpr hz)

theorem nni_ranks {α : Type*} (i : ℕ) (x y z : Shape α) :
    ranks (.fork (i + 1) (.fork i x y) z) =
      ranks (.fork (i + 1) (.fork i x z) y) := by
  ext q
  simp only [ranks, Finset.mem_insert, Finset.mem_union]
  tauto

theorem ranks_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (h : ranks s = ranks t) : ranks (plug c s) = ranks (plug c t) := by
  induction c with
  | hole => exact h
  | left r c y ih => simp only [plug, ranks, ih]
  | right r x c ih => simp only [plug, ranks, ih]

theorem bags_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (hr : rankBag s = rankBag t) (hl : leafBag s = leafBag t) :
    rankBag (plug c s) = rankBag (plug c t) ∧
    leafBag (plug c s) = leafBag (plug c t) := by
  induction c with
  | hole => exact ⟨hr, hl⟩
  | left r c y ih => simp only [plug, rankBag, leafBag, ih.1, ih.2, and_self]
  | right r x c ih => simp only [plug, rankBag, leafBag, ih.1, ih.2, and_self]

theorem ranked_plug_inner {α : Type*} {N : ℕ} (c : Context α)
    (s : Shape α) (h : Ranked N (plug c s)) : Ranked N s := by
  revert h
  induction c with
  | hole => intro h; exact h
  | left r c y ih => intro h; exact ih h.2.1
  | right r x c ih => intro h; exact ih h.2.2.1

theorem unique_plug_inner {α : Type*} (c : Context α) (s : Shape α)
    (h : Unique (plug c s)) : Unique s := by
  revert h
  induction c with
  | hole => intro h; exact h
  | left r c y ih => intro h; exact ih (unique_children h).1
  | right r x c ih => intro h; exact ih (unique_children h).2

/-- A ranked replacement with the same rank set remains ranked in any context. -/
theorem ranked_plug_replace {α : Type*} {N : ℕ} (c : Context α)
    {s t : Shape α} (ht : Ranked N t) (hr : ranks s = ranks t)
    (h : Ranked N (plug c s)) : Ranked N (plug c t) := by
  revert h
  induction c with
  | hole => intro h; exact ht
  | left r c y ih =>
      intro h
      refine ⟨h.1, ih h.2.1, h.2.2.1, ?_⟩
      intro q hq
      apply h.2.2.2 q
      rw [ranks_plug_congr c hr]
      exact hq
  | right r x c ih =>
      intro h
      refine ⟨h.1, h.2.1, ih h.2.2.1, ?_⟩
      intro q hq
      apply h.2.2.2 q
      rw [ranks_plug_congr c hr]
      exact hq

/-- The target-directed NNI preserves complete raw DCT validity at any depth. -/
theorem nni_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (c : Context α) (x y z : Shape α)
    (h : DCTValid N u (plug c (.fork (i + 1) (.fork i x y) z))) :
    DCTValid N u (plug c (.fork (i + 1) (.fork i x z) y)) := by
  have hlocal := ranked_plug_inner c _ h.1
  have hunique := unique_plug_inner c _ h.2.1
  have hr := nni_ranks i x y z
  have hnew := nni_ranked hlocal (nni_rank_absent hunique)
  rcases nni_bags i x y z with ⟨hrb, hlb⟩
  rcases bags_plug_congr c hrb hlb with ⟨hrc, hlc⟩
  refine ⟨ranked_plug_replace c hnew hr h.1, ?_, ?_, h.2.2.2⟩
  · change (rankBag (plug c _)).Nodup ∧ (leafBag (plug c _)).Nodup
    rw [← hrc, ← hlc]
    exact h.2.1
  · rw [← ranks_plug_congr c hr]
    exact h.2.2.1

theorem ranks_subset_plug {α : Type*} (c : Context α) (s : Shape α) :
    ranks s ⊆ ranks (plug c s) := by
  induction c with
  | hole => exact fun q hq => hq
  | left r c y ih =>
      intro q hq
      simp only [plug, ranks, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (ih hq))
  | right r x c ih =>
      intro q hq
      simp only [plug, ranks, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ih hq))

/-- A fixed lower-ranked subtree is preserved even when the NNI occurs deep
inside a raw tree; subtrees outside the changed branch are retained as well. -/
theorem nni_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (c : Context α) {s x y z : Shape α} (small : RootBelow i s)
    (ht : Ranked N (plug c (.fork (i + 1) (.fork i x y) z)))
    (h : Subtree s (plug c (.fork (i + 1) (.fork i x y) z))) :
    Subtree s (plug c (.fork (i + 1) (.fork i x z) y)) := by
  revert ht h
  induction c with
  | hole => intro ht h; exact nni_preserves_lower_subtree small h
  | left r c v ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c (.fork (i + 1) (.fork i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_left _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left (ih ht.2.1 hs)
      | right hs => exact Subtree.right hs
  | right r v c ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c (.fork (i + 1) (.fork i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_right _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left hs
      | right hs => exact Subtree.right (ih ht.2.2.1 hs)

theorem lca_rank_mem {α : Type*} [DecidableEq α] (a b : α)
    (t : Shape α) {r : ℕ} (h : lca a b t = some r) : r ∈ ranks t := by
  revert h
  induction t with
  | leaf z => intro h; simp [lca] at h
  | fork q x y ihx ihy =>
      intro h
      simp only [lca] at h
      split_ifs at h with hx hy
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihx h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihy h))
      · have heq : q = r := Option.some.inj h
        subst r
        simp [ranks]

theorem ranked_rank_bound {α : Type*} {N : ℕ} (t : Shape α)
    (ht : Ranked N t) {r : ℕ} (h : r ∈ ranks t) : r < N := by
  cases t with
  | leaf a => simp [ranks] at h
  | fork q x y =>
      simp only [ranks, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact ht.1
      · exact lt_trans (ht.2.2.2 r h) ht.1

theorem ranked_fork_swap {α : Type*} (N r : ℕ) (x y : Shape α) :
    Ranked N (.fork r x y) ↔ Ranked N (.fork r y x) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
    intro q hq
    exact h.2.2.2 q (by simpa only [Finset.union_comm] using hq)
  · intro h
    refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
    intro q hq
    exact h.2.2.2 q (by simpa only [Finset.union_comm] using hq)

theorem ranked_forkWith_iff {α : Type*} (forward : Bool) (N r : ℕ)
    (x y : Shape α) :
    Ranked N (forkWith forward r x y) ↔ Ranked N (.fork r x y) := by
  cases forward with
  | false => exact ranked_fork_swap N r y x
  | true => rfl

theorem nni_oriented_ranked {α : Type*} {N i : ℕ} (outer inner : Bool)
    {x y z : Shape α}
    (h : Ranked N (forkWith outer (i + 1) (forkWith inner i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  have hn : Ranked N (.fork (i + 1) (.fork i x y) z) := by
    simpa only [ranked_forkWith_iff, Ranked, ranks_forkWith, ranks] using h
  have hnew := nni_ranked hn notin
  simpa only [ranked_forkWith_iff, Ranked, ranks_forkWith, ranks] using hnew

theorem nni_oriented_bags {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    rankBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      rankBag (forkWith outer (i + 1) (forkWith inner i x z) y) ∧
    leafBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      leafBag (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  constructor <;>
    simp [rankBag_forkWith, leafBag_forkWith, add_assoc, add_comm, add_left_comm]

theorem nni_oriented_ranks {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    ranks (forkWith outer (i + 1) (forkWith inner i x y) z) =
      ranks (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  ext q
  simp only [ranks_forkWith, Finset.mem_insert, Finset.mem_union]
  tauto

/-- Complete validity for every raw child-order pattern of a contextual NNI. -/
theorem nni_oriented_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (outer inner : Bool) (c : Context α) (x y z : Shape α)
    (h : DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  have hlocal := ranked_plug_inner c _ h.1
  have hunique := unique_plug_inner c _ h.2.1
  have hnormal : Unique (.fork (i + 1) (.fork i x y) z) := by
    simpa only [Unique, rankBag_forkWith, leafBag_forkWith, rankBag, leafBag] using hunique
  have hr := nni_oriented_ranks i outer inner x y z
  have hnew := nni_oriented_ranked outer inner hlocal (nni_rank_absent hnormal)
  rcases nni_oriented_bags i outer inner x y z with ⟨hrb, hlb⟩
  rcases bags_plug_congr c hrb hlb with ⟨hrc, hlc⟩
  refine ⟨ranked_plug_replace c hnew hr h.1, ?_, ?_, h.2.2.2⟩
  · change (rankBag (plug c _)).Nodup ∧ (leafBag (plug c _)).Nodup
    rw [← hrc, ← hlc]
    exact h.2.1
  · rw [← ranks_plug_congr c hr]
    exact h.2.2.1

theorem lower_subtree_fork_iff {α : Type*} {i r : ℕ}
    {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (.fork r x y) ↔ Subtree s x ∨ Subtree s y := by
  constructor
  · intro h
    cases h with
    | here => change r < i at small; omega
    | left hs => exact Or.inl hs
    | right hs => exact Or.inr hs
  · rintro (h | h)
    · exact Subtree.left h
    · exact Subtree.right h

theorem lower_subtree_forkWith_iff {α : Type*} {i r : ℕ}
    (forward : Bool) {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (forkWith forward r x y) ↔ Subtree s x ∨ Subtree s y := by
  cases forward with
  | false =>
      change Subtree s (.fork r y x) ↔ Subtree s x ∨ Subtree s y
      rw [lower_subtree_fork_iff small hr]
      exact or_comm
  | true => exact lower_subtree_fork_iff small hr

theorem nni_oriented_preserves_lower_subtree {α : Type*} {i : ℕ}
    (outer inner : Bool) {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (forkWith outer (i + 1) (forkWith inner i x y) z)) :
    Subtree s (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  rw [lower_subtree_forkWith_iff outer small (by omega),
    lower_subtree_forkWith_iff inner small (le_refl i)] at h
  rw [lower_subtree_forkWith_iff outer small (by omega),
    lower_subtree_forkWith_iff inner small (le_refl i)]
  tauto

theorem nni_oriented_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (outer inner : Bool) (c : Context α) {s x y z : Shape α}
    (small : RootBelow i s)
    (ht : Ranked N (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)))
    (h : Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  revert ht h
  induction c with
  | hole => intro ht h; exact nni_oriented_preserves_lower_subtree outer inner small h
  | left r c v ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c
          (forkWith outer (i + 1) (forkWith inner i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks_forkWith])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_left _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left (ih ht.2.1 hs)
      | right hs => exact Subtree.right hs
  | right r v c ih =>
      intro ht h
      have hin : i + 1 ∈ ranks (plug c
          (forkWith outer (i + 1) (forkWith inner i x y) z)) :=
        ranks_subset_plug c _ (by simp [ranks_forkWith])
      cases h with
      | here =>
          have hl := ht.2.2.2 (i + 1) (Finset.mem_union_right _ hin)
          change r < i at small
          omega
      | left hs => exact Subtree.left hs
      | right hs => exact Subtree.right (ih ht.2.2.1 hs)

/-- Every certified raw crossing preserves actual DCT validity. In particular,
no valid-output premise is built into Crossing or used by this proof. The
source's preceding gap jump supplies the consecutive-time condition. -/
theorem crossing_preserves_dct_valid {α : Type*} [DecidableEq α]
    {N : ℕ} {u : Profile} {a b : α} {s t : Shape α} {j k : ℕ}
    (cross : Crossing a b s j t k) (valid : DCTValid N u s) :
    DCTValid N u t := by
  cases cross with
  | rank _ _ hat noedge =>
      have hi : k + 1 < N := ranked_rank_bound s valid.1 (lca_rank_mem a b s hat)
      exact rank_swap_dct_valid valid hi noedge
  | nni _ c x y z ha hb hxz hyz hao hbo =>
      exact nni_context_dct_valid c x y z valid
  | oriented _ outer inner c x y z pair hxz hyz hao hbo =>
      exact nni_oriented_context_dct_valid outer inner c x y z valid

end CompressedDCT

/- Source module: CompressedDCT.Suffix -/
namespace CompressedDCT

/-- Restricting to the unprocessed suffix gives exactly a valid local clock. -/
theorem tail_clock_valid {N p : ℕ} {u : Profile} (hu : ClockValid N u) :
    ClockValid (N - p) (tailProfile p u) := by
  constructor
  · intro j hj
    exact hu.1 (p + j) (by omega)
  · intro i j hij hj
    exact hu.2 (p + i) (p + j) (by omega) (by omega)

/-- The source's next-time lower bound yields the full suffix gap precondition. -/
theorem suffix_baseline {N p k : ℕ} {u : Profile} (hu : ClockValid N u)
    (start : k ≤ u p) :
    ∀ j, j < N - p → k + j ≤ u (p + j) := by
  intro j hj
  have h := clock_spacing hu (i := p) (j := p + j) (by omega) (by omega)
  have e : p + j - p = j := by omega
  rw [e] at h
  omega

/-- The concrete later-phase stable push never lowers any clock coordinate. -/
theorem offset_raised_ge (N p r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ offsetRaised N p r u j := by
  by_cases h : p ≤ j ∧ j < N
  · have e : p + (j - p) = j := Nat.add_sub_of_le h.1
    simp only [offsetRaised, splice, if_pos h, raised, tailProfile, e]
    exact le_max_left _ _
  · simp [offsetRaised, splice, h]

/-- In particular, every previously fixed rank keeps exactly its timestamp. -/
theorem offset_raised_prefix {N p r j : ℕ} (u : Profile) (hj : j < p) :
    offsetRaised N p r u j = u j := by
  simp [offsetRaised, splice, show ¬p ≤ j by omega]

/-- The global clock is valid after a stable push on any unprocessed suffix.
No cleared-prefix lower-bound premise is required. -/
theorem offset_raised_clock_valid {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (p r : ℕ) :
    ClockValid N (offsetRaised N p r u) := by
  constructor
  · intro j hj
    exact lt_of_lt_of_le (hu.1 j hj) (offset_raised_ge N p r u j)
  · intro i j hij hj
    have hi : i < N := by omega
    by_cases hpi : p ≤ i
    · have hpj : p ≤ j := by omega
      have ei : p + (i - p) = i := Nat.add_sub_of_le hpi
      have ej : p + (j - p) = j := Nat.add_sub_of_le hpj
      simpa only [offsetRaised, splice, if_pos (And.intro hpi hi),
        if_pos (And.intro hpj hj), raised, tailProfile, ei, ej] using
        (max_lt_max (hu.2 i j hij hj) (show r + (i - p) < r + (j - p) by omega))
    · have hprefix : offsetRaised N p r u i = u i :=
        offset_raised_prefix u (by omega)
      rw [hprefix]
      exact lt_of_lt_of_le (hu.2 i j hij hj) (offset_raised_ge N p r u j)

/-- Reindexing the changed suffix accounts for exactly its clock increments. -/
theorem splice_cost {N p : ℕ} (hp : p ≤ N) (u v : Profile) :
    (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      ∑ j ∈ Finset.range (N - p), (v j - u (p + j)) := by
  have hsplit : (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      (∑ j ∈ Finset.range p, (splice N p u v j - u j)) +
      ∑ j ∈ Finset.range (N - p), (splice N p u v (p + j) - u (p + j)) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hp]
  rw [hsplit]
  have zero : (∑ j ∈ Finset.range p, (splice N p u v j - u j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h : ¬p ≤ j := by have := Finset.mem_range.mp hj; omega
    simp [splice, h]
  rw [zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : p + j < N := by have := Finset.mem_range.mp hj; omega
  simp [splice, hlt]

/-- A stable suffix push has a legal unit expansion of its exact increment cost. -/
theorem offset_raised_path {N p r : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N) :
    ClockPath N u (offsetRaised N p r u)
      (∑ j ∈ Finset.range (N - p),
        (raised r (tailProfile p u) j - tailProfile p u j)) := by
  have path := suffix_path hu (offset_raised_clock_valid hu p r)
    (fun j _ => offset_raised_ge N p r u j)
  have endpoint : suffix N 0 u (offsetRaised N p r u) = offsetRaised N p r u := by
    funext j
    by_cases hj : j < N
    · simp [suffix, hj]
    · simp [suffix, offsetRaised, splice, hj]
  rw [endpoint] at path
  have cost := splice_cost hp u (raised r (tailProfile p u))
  simpa only [offsetRaised, cost, tailProfile] using path

/-- The whole absent-time interval at an arbitrary target phase has the same
full raw clock state and source cost, and an honest legal unit expansion. -/
theorem suffix_gap_compression {N p k s : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N)
    (lower : ∀ j, j < N - p → k + j ≤ u (p + j)) :
    splice N p u (sweep k s (tailProfile p u)) = offsetRaised N p (k + s) u ∧
    sweepCharge (N - p) k s (tailProfile p u) =
      (∑ j ∈ Finset.range (N - p),
        (raised (k + s) (tailProfile p u) j - tailProfile p u j)) ∧
    ClockPath N u (offsetRaised N p (k + s) u)
      (sweepCharge (N - p) k s (tailProfile p u)) := by
  have cost := general_gap_cost (N := N - p) (s := s) (u := tailProfile p u) lower
  refine ⟨?_, cost, ?_⟩
  · funext j
    by_cases hj : p ≤ j ∧ j < N
    · simpa only [offsetRaised, splice, if_pos hj] using
        sweep_on_domain (N := N - p) (s := s) (u := tailProfile p u) lower
          (j - p) (by omega)
    · simp [offsetRaised, splice, hj]
  · rw [cost]
    exact offset_raised_path hu hp

/-- Height control for the concrete suffix update uses exactly the target's
remaining number of internal vertices. -/
theorem offset_raised_height {N p r m : ℕ} {u : Profile}
    (bound : ∀ j, j < N → u j ≤ m) (room : r + (N - p) ≤ m + 1) :
    ∀ j, j < N → offsetRaised N p r u j ≤ m := by
  intro j hj
  by_cases hpj : p ≤ j
  · have e : p + (j - p) = j := Nat.add_sub_of_le hpj
    simp only [offsetRaised, splice, if_pos (And.intro hpj hj), raised, tailProfile, e]
    exact max_le (bound j hj) (by omega)
  · simpa [offsetRaised, splice, hpj] using bound j hj

/-- Every endpoint of a clock expansion remains a valid raw discrete tree. -/
theorem clock_path_dct_valid {α : Type*} {N k : ℕ} {u v : Profile}
    {t : Shape α} (path : ClockPath N u v k) (valid : DCTValid N u t) :
    DCTValid N v t := by
  cases path with
  | refl => exact valid
  | snoc path step => exact ⟨valid.1, valid.2.1, valid.2.2.1, step.2.1⟩

/-- Lowering one rank to any positive time above every earlier rank is valid.
The upper side follows from the original clock and the fact that this is a decrease. -/
theorem lower_clock_valid {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockValid N (Function.update u i r) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; simpa using positive
    · simpa [Function.update, e] using hu.1 j hj
  · intro j k hjk hk
    by_cases ej : j = i
    · subst j
      have ek : k ≠ i := by omega
      have h := hu.2 i k hjk hk
      simpa [Function.update, ek] using lt_of_le_of_lt decrease h
    · by_cases ek : k = i
      · subst k
        simpa [Function.update, ej] using above j hjk
      · simpa [Function.update, ej, ek] using hu.2 j k hjk hk

/-- A concrete downward jump, including the final target-time jump, expands
legally without enumerating the empty integer times in its construction. -/
theorem lower_clock_path {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i < N) (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockPath N u (Function.update u i r) (u i - r) := by
  have endpoint := lower_clock_valid hu positive decrease above
  have restore : Function.update u i (r + (u i - r)) = u := by
    rw [Nat.add_sub_of_le decrease]
    funext j
    by_cases e : j = i
    · subst j; simp
    · simp [Function.update, e]
  have start : ClockValid N (Function.update u i (r + (u i - r))) := by
    rw [restore]
    exact hu
  simpa only [restore] using length_block_down hi endpoint start

/-- Jumping immediately above the occupied predecessor supplies precisely
the consecutive-time condition required by the next rank/NNI event. -/
theorem predecessor_pull {N i : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i + 1 < N) :
    ClockPath N u (Function.update u (i + 1) (u i + 1))
      (u (i + 1) - (u i + 1)) ∧
    (Function.update u (i + 1) (u i + 1)) (i + 1) =
      (Function.update u (i + 1) (u i + 1)) i + 1 := by
  constructor
  · apply lower_clock_path hu hi (by omega)
    · have h := hu.2 i (i + 1) (by omega) hi
      omega
    · intro j hj
      by_cases e : j = i
      · subst j; omega
      · have hlt : j < i := by omega
        have h := hu.2 j i hlt (by omega)
        omega
  · simp [Function.update, show i ≠ i + 1 by omega]

end CompressedDCT
