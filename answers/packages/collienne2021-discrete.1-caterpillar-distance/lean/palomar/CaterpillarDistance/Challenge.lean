import Mathlib

/-! Independent challenge. Concrete definitions and theorem signatures
match the complete replay; theorem bodies are intentional placeholders. -/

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
  sorry

theorem fine_second_minimum {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) :
    h.height (o (0 : Fin (n + 1)).succ) = h.base := by
  sorry

theorem fine_cover {n : ℕ} (h : Profile (Fin (n + 2))) :
    ∃ o : FineOrder n, InFine o h := by
  sorry

theorem fine_order_cherry_distinct {n : ℕ} (o : FineOrder n) :
    o 0 ≠ o (0 : Fin (n + 1)).succ := by
  sorry

theorem fine_in_cherry_chart {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) :
    InChart (o 0) (o (0 : Fin (n + 1)).succ) h := by
  sorry

theorem fine_shared_chart {n : ℕ} {o : FineOrder n}
    {h g : Profile (Fin (n + 2))} (hh : InFine o h) (hg : InFine o g) :
    SharedChart h g := by
  sorry

theorem fine_cost_eq_chartCost {n : ℕ} {o : FineOrder n}
    {h g : Profile (Fin (n + 2))} (hh : InFine o h) (hg : InFine o g) :
    fineCost o h g = chartCost h g := by
  sorry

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
  sorry

def swapFineOrder {n : ℕ} (o : FineOrder n) (i j : Fin (n + 2)) : FineOrder n :=
  (Equiv.swap i j).trans o

/-- At an equal-height face, swapping the relevant labels changes no physical
attachment.  Adjacent swaps give the ordinary ranked-caterpillar face gluings. -/
theorem equal_height_swap {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (i j : Fin (n + 2))
    (heq : h.height (o i) = h.height (o j)) :
    h.height ∘ swapFineOrder o i j = h.height ∘ o := by
  sorry

theorem equal_height_swap_inFine {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (i j : Fin (n + 2))
    (ho : InFine o h) (heq : h.height (o i) = h.height (o j)) :
    InFine (swapFineOrder o i j) h := by
  sorry

end CaterpillarDistance

end

/- Source module: CaterpillarDistance.Potential -/
namespace CaterpillarDistance

noncomputable section

theorem bottleneck_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) (i : ι) :
    bottleneck h g ≤ max (h.height i) (g.height i) := by
  sorry

theorem bottleneck_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : ∃ i, bottleneck h g = max (h.height i) (g.height i) := by
  sorry

theorem bases_le_bottleneck {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : h.base ≤ bottleneck h g ∧ g.base ≤ bottleneck h g := by
  sorry

theorem sum_split_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    (∑ i, f i) = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
  sorry

theorem abs_sub_twice_max (a x : ℝ) : |a-x| - 2*max a x = -a-x := by
  sorry

theorem capped_score_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h u v : ι → ℝ) {A tu tv : ℝ}
    (hu : CapMinimum s h u A tu) (hv : CapMinimum s h v A tv) :
    (∑ i ∈ s, |h i-v i|) - 2*tv - ((∑ i ∈ s, |h i-u i|) - 2*tu)
      ≤ ∑ i ∈ s, |u i-v i| := by
  sorry

theorem capped_score_lipschitz {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h u v : ι → ℝ) {A tu tv : ℝ}
    (hu : CapMinimum s h u A tu) (hv : CapMinimum s h v A tv) :
    |((∑ i ∈ s, |h i-v i|) - 2*tv) - ((∑ i ∈ s, |h i-u i|) - 2*tu)|
      ≤ ∑ i ∈ s, |u i-v i| := by
  sorry

theorem cherry_scalar_ordered (a b x M : ℝ) (hab : a ≤ b)
    (hxM : x ≤ M) (hM : M ≤ max a x) :
    |a-x| + |b-x| + x - 2*M = |x-b| + a - 2*min a M := by
  sorry

theorem cherry_scalar (a b x M : ℝ) (hxM : x ≤ M)
    (hM : M ≤ max (min a b) x) :
    |a-x| + |b-x| + x - 2*M = |x-max a b| + min a b - 2*min (min a b) M := by
  sorry

theorem chart_cap_minimum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (h q : Profile ι) {a b : ι} (hc : InChart a b q) :
    CapMinimum ((Finset.univ.erase a).erase b) h.height q.height
      (min (h.height a) (h.height b))
      (min (min (h.height a) (h.height b)) (bottleneck h q)) := by
  sorry

theorem potential_chart_expression {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (h q : Profile ι) {a b : ι} (hab : a ≠ b) (hc : InChart a b q) :
    formula h q = h.base + min (h.height a) (h.height b)
      + |q.base-max (h.height a) (h.height b)|
      + ((∑ i ∈ (Finset.univ.erase a).erase b, |h.height i-q.height i|)
        - 2*min (min (h.height a) (h.height b)) (bottleneck h q)) := by
  sorry

theorem chart_cost_expression {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : Profile ι) {a b : ι} (hab : a ≠ b)
    (hu : InChart a b u) (hv : InChart a b v) :
    chartCost u v = |u.base-v.base|
      + ∑ i ∈ (Finset.univ.erase a).erase b, |u.height i-v.height i| := by
  sorry

theorem potential_chart_lipschitz {ι : Type*} [Fintype ι] [Nonempty ι]
    (h u v : Profile ι) (shared : SharedChart u v) :
    |formula h v-formula h u| ≤ chartCost u v := by
  sorry

theorem formula_self {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : Profile ι) : formula h h = 0 := by
  sorry

theorem chart_walk_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (h : Profile ι) {u v : Profile ι} (w : ChartWalk u v) :
    formula h v-formula h u ≤ chartWalkCost w := by
  sorry

end

end CaterpillarDistance

/- Source module: CaterpillarDistance.Upper -/
namespace CaterpillarDistance

noncomputable section

theorem raised_in_chart {ι : Type*} (h : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) {a b : ι} (hc : InChart a b h) :
    InChart a b (raised h M hm) := by
  sorry

theorem middle_in_left_chart {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) {a b : ι} (hc : InChart a b h) :
    InChart a b (middle h g M hm) := by
  sorry

theorem middle_in_right_chart {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) (gm : g.base ≤ M) {a b : ι} (hc : InChart a b g) :
    InChart a b (middle h g M hm) := by
  sorry

theorem shared_raise {ι : Type*} (h : Profile ι) (M : ℝ) (hm : h.base ≤ M) :
    SharedChart h (raised h M hm) := by
  sorry

theorem shared_middle_left {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) : SharedChart (raised h M hm) (middle h g M hm) := by
  sorry

theorem shared_middle_right {ι : Type*} (h g : Profile ι) (M : ℝ)
    (hm : h.base ≤ M) (gm : g.base ≤ M) :
    SharedChart (middle h g M hm) (raised g M gm) := by
  sorry

theorem shared_lower {ι : Type*} (g : Profile ι) (M : ℝ) (gm : g.base ≤ M) :
    SharedChart (raised g M gm) g := by
  sorry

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
  sorry

theorem four_piece_leaf_length {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) (M : ℝ) (hm : h.base ≤ M) (gm : g.base ≤ M)
    (below : ∀ i, M ≤ max (h.height i) (g.height i)) :
    leafL1 h (raised h M hm) + leafL1 (raised h M hm) (middle h g M hm)
      + leafL1 (middle h g M hm) (raised g M gm) + leafL1 (raised g M gm) g
      = leafL1 h g := by
  sorry

theorem four_piece_cost {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : chartWalkCost (fourPiece h g) = formula h g := by
  sorry

theorem chart_distance_formula {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : chartDistance h g = formula h g := by
  sorry

theorem formula_nonnegative {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) : 0 ≤ formula h g := by
  sorry

theorem formula_shared_chart {ι : Type*} [Fintype ι] [Nonempty ι]
    (h g : Profile ι) (shared : SharedChart h g) : formula h g = chartCost h g := by
  sorry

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
  sorry

def FineWalk.toChart {n : ℕ} {h g : Profile (Fin (n+2))} :
    FineWalk h g → ChartWalk h g
  | .nil h => .nil h
  | .segment _ h g hh hg tail => .segment h g (fine_shared_chart hh hg) tail.toChart

theorem fine_to_chart_cost {n : ℕ} {h g : Profile (Fin (n+2))}
    (p : FineWalk h g) : chartWalkCost p.toChart = fineWalkCost p := by
  sorry

theorem profile_ext {ι : Type*} {h g : Profile ι} (he : h.height = g.height) : h = g := by
  sorry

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
  sorry

theorem chartBlend_one {ι : Type*} (h g : Profile ι) (shared : SharedChart h g) :
    chartBlend h g shared timeOne = g := by
  sorry

theorem affine_sub (x y t u : ℝ) : affine x y t-affine x y u = (u-t)*(x-y) := by
  sorry

theorem chartBlend_cost {ι : Type*} [Fintype ι] (h g : Profile ι)
    (shared : SharedChart h g) (t u : UnitTime) (htu : t.val ≤ u.val) :
    chartCost (chartBlend h g shared t) (chartBlend h g shared u)
      = (u.val-t.val)*chartCost h g := by
  sorry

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
  sorry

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
  sorry

theorem chart_segment_refines (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (h g : Profile (Fin (n+2))) (shared : SharedChart h g) :
    ∃ p : FineWalk h g, fineWalkCost p = chartCost h g := by
  sorry

theorem chart_walk_refines (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {h g : Profile (Fin (n+2))} (p : ChartWalk h g) :
    ∃ q : FineWalk h g, fineWalkCost q = chartWalkCost p := by
  sorry

theorem fine_distance_eq_chart (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (h g : Profile (Fin (n+2))) : fineDistance h g = chartDistance h g := by
  sorry

theorem caterpillar_l1_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (h g : Profile (Fin (n+2))) : fineDistance h g = formula h g := by
  sorry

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

theorem l1_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l1 u v := by
  sorry

theorem l1_self {N : ℕ} (u : Clock N) : l1 u u = 0 := by
  sorry

theorem l1_symm {N : ℕ} (u v : Clock N) : l1 u v = l1 v u := by
  sorry

theorem l1_triangle {N : ℕ} (u v w : Clock N) :
    l1 u w ≤ l1 u v + l1 v w := by
  sorry

theorem l1_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u v : Clock N) :
    l1 (fun i => a*u i) (fun i => a*v i) = a*l1 u v := by
  sorry

theorem l1_translate {N : ℕ} (b : ℝ) (u v : Clock N) :
    l1 (fun i => u i+b) (fun i => v i+b) = l1 u v := by
  sorry

theorem l2_nonneg {N : ℕ} (u v : Clock N) : 0 ≤ l2 u v := by
  sorry

theorem l2_self {N : ℕ} (u : Clock N) : l2 u u = 0 := by
  sorry

theorem l2_symm {N : ℕ} (u v : Clock N) : l2 u v = l2 v u := by
  sorry

theorem l2_sq {N : ℕ} (u v : Clock N) :
    (l2 u v)^2 = ∑ i, (u i-v i)^2 := by
  sorry

theorem l2_le_l1 {N : ℕ} (u v : Clock N) : l2 u v ≤ l1 u v := by
  sorry

theorem l1_le_sqrt_mul_l2 {N : ℕ} (u v : Clock N) :
    l1 u v ≤ Real.sqrt N * l2 u v := by
  sorry

theorem l2_triangle {N : ℕ} (u v w : Clock N) :
    l2 u w ≤ l2 u v + l2 v w := by
  sorry

theorem walk_cost_comparison {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (w : Walk Adj x y) :
    walkCost l2 w ≤ walkCost l1 w ∧
      walkCost l1 w ≤ Real.sqrt N * walkCost l2 w := by
  sorry

theorem walk_cost_nonneg {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y}
    (norm : Clock N → Clock N → ℝ) (hn : ∀ u v, 0 ≤ norm u v)
    (w : Walk Adj x y) : 0 ≤ walkCost norm w := by
  sorry

theorem walk_projection_lower {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ)
    (self : ∀ u, norm u u = 0)
    (triangle : ∀ u v w, norm u w ≤ norm u v+norm v w)
    {x y} (w : Walk Adj x y) : norm x.2 y.2 ≤ walkCost norm w := by
  sorry

theorem translated_l1 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l1 u (fun i => u i+a) = (N:ℝ)*a := by
  sorry

theorem translated_l2 {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : Clock N) :
    l2 u (fun i => u i+a) = Real.sqrt N*a := by
  sorry

theorem distance_in_one_chamber {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u v : Clock N}
    (hu : Cone u) (hv : Cone v)
    (norm : Clock N → Clock N → ℝ)
    (nonneg : ∀ x y, 0 ≤ norm x y) (self : ∀ x, norm x x = 0)
    (triangle : ∀ x y z, norm x z ≤ norm x y+norm y z) :
    distance Adj norm (c,u) (c,v) = norm u v := by
  sorry

theorem cone_translate {N : ℕ} {u : Clock N} (hu : Cone u)
    {a : ℝ} (ha : 0 ≤ a) : Cone (fun i => u i+a) := by
  sorry

theorem sharp_dimension_example {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} (c : C) {u : Clock N} (hu : Cone u) :
    distance Adj l1 (c,u) (c,fun i => u i+1) = (N:ℝ) ∧
    distance Adj l2 (c,u) (c,fun i => u i+1) = Real.sqrt N := by
  sorry

theorem distance_norm_comparison {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × Clock N}
    (paths : Nonempty (Walk Adj x y)) :
    distance Adj l2 x y ≤ distance Adj l1 x y ∧
      distance Adj l1 x y ≤ Real.sqrt N * distance Adj l2 x y := by
  sorry

theorem root_raise_cone {N : ℕ} {u : Clock (N+1)} (hu : Cone u) :
    Cone (Function.update u (Fin.last N) (u (Fin.last N)+1)) := by
  sorry

theorem root_raise_l1 {N : ℕ} (u : Clock (N+1)) :
    l1 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  sorry

theorem root_raise_l2 {N : ℕ} (u : Clock (N+1)) :
    l2 u (Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  sorry

theorem sharp_single_coordinate {N : ℕ} {C : Type*}
    {Adj : Slot (N+1) → C → C → Prop} (c : C) {u : Clock (N+1)} (hu : Cone u) :
    distance Adj l1 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 ∧
    distance Adj l2 (c,u) (c,Function.update u (Fin.last N) (u (Fin.last N)+1)) = 1 := by
  sorry

theorem no_scalar_conversion (N : ℕ) {C : Type*}
    {Adj : Slot (N+2) → C → C → Prop} (c : C) :
    ¬ ∃ a : ℝ, ∀ u v : Clock (N+2), Cone u → Cone v →
      a*distance Adj l1 (c,u) (c,v) = distance Adj l2 (c,u) (c,v) := by
  sorry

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
  sorry

theorem slack_cone {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {u : IClock N} (hu : IValid u) : Cone (slack δ u) := by
  sorry

theorem quantize_facet {N : ℕ} {δ : ℝ} {u : Clock N} (i : Slot N)
    (htie : u i.lo = u i.hi) :
    quantize δ u i.hi = quantize δ u i.lo + 1 := by
  sorry

theorem slack_facet {N : ℕ} (δ : ℝ) {u : IClock N} (i : Slot N)
    (hunit : u i.hi = u i.lo + 1) : slack δ u i.lo = slack δ u i.hi := by
  sorry

theorem l1_slack {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u v : IClock N) :
    l1 (slack δ u) (slack δ v) = δ * il1 u v := by
  sorry

theorem roundedSlack_formula {N : ℕ} (δ : ℝ) (u : Clock N) (i : Fin N) :
    roundedSlack δ u i = δ * ((Int.floor (u i / δ) : ℝ) + 1) := by
  sorry

theorem roundedSlack_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |roundedSlack δ u i - u i| ≤ δ := by
  sorry

theorem roundedSlack_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (roundedSlack δ u) ≤ (N : ℝ) * δ := by
  sorry

theorem roundedSlack_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (roundedSlack δ u) := by
  sorry

theorem quantize_segment_bound {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u v : Clock N) :
    δ * il1 (quantize δ u) (quantize δ v) ≤ l1 u v + 2 * (N : ℝ) * δ := by
  sorry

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
    {x y} (w : Walk Adj x y) : 0 ≤ walkError w := by
  sorry

theorem liftWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 < δ)
    (w : Walk Adj x y) :
    δ * gridCost (liftWalk δ hδ w) ≤ walkCost l1 w + δ * walkError w := by
  sorry

theorem projectGridWalk_cost_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} {δ : ℝ} (hδ : 0 ≤ δ)
    (w : GridWalk Adj x y) :
    walkCost l1 (projectGridWalk δ hδ w) ≤ δ * gridCost w := by
  sorry

def appendWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y z} : Walk Adj x y → Walk Adj y z → Walk Adj x z
  | .nil _ _ _, q => q
  | .segment c u v hu hv tail, q => .segment c u v hu hv (appendWalk tail q)
  | .facet c d i u hu tie edge tail, q => .facet c d i u hu tie edge (appendWalk tail q)

theorem appendWalk_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (norm : Clock N → Clock N → ℝ) {x y z} (p : Walk Adj x y) (q : Walk Adj y z) :
    walkCost norm (appendWalk p q) = walkCost norm p + walkCost norm q := by
  sorry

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
  sorry

theorem walkCost_l1_nonneg {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : 0 ≤ walkCost l1 w := by
  sorry

theorem distance_l1_le_walk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} (w : Walk Adj x y) : distance Adj l1 x y ≤ walkCost l1 w := by
  sorry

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
  sorry

theorem distance_l1_endpoints_lipschitz {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v u' v' : Clock N}
    (hu : Cone u) (hv : Cone v) (hu' : Cone u') (hv' : Cone v')
    (paths : Nonempty (Walk Adj (c,u) (d,v)))
    (paths' : Nonempty (Walk Adj (c,u') (d,v'))) :
    |distance Adj l1 (c,u) (d,v) - distance Adj l1 (c,u') (d,v')| ≤
      l1 u u' + l1 v v' := by
  sorry

def GridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : GridWalk Adj x y, gridCost q = D) ∧
    ∀ q : GridWalk Adj x y, D ≤ gridCost q

theorem le_of_scaled_small_errors {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) : a ≤ b := by
  sorry

theorem distance_eq_grid_limit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} {u v : Clock N}
    (hu : Cone u) (hv : Cone v) (D : ℝ → ℝ) (L : ℝ)
    (shortest : ∀ δ : ℝ, 0 < δ →
      GridMinimum Adj (c,quantize δ u) (d,quantize δ v) (D δ))
    (limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ * D δ - L| ≤ ε) :
    distance Adj l1 (c,u) (d,v) = L := by
  sorry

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
  sorry

def chosenOrder {n : ℕ} (c : CatChamber n) : FineOrder n :=
  Classical.choose c.realizes

theorem chosenOrder_realizes {n : ℕ} (c : CatChamber n) (j : Fin (n + 1)) :
    c.clades j = prefixClade (chosenOrder c) j := by
  sorry

def parentSlot {n : ℕ} (p : Fin (n + 2)) : Fin (n + 1) :=
  ⟨p.val - 1, by have := p.isLt; omega⟩

theorem parentSlot_zero {n : ℕ} : parentSlot (0 : Fin (n + 2)) = 0 := by
  sorry

theorem parentSlot_succ {n : ℕ} (i : Fin (n + 1)) : parentSlot i.succ = i := by
  sorry

theorem parentSlot_monotone {n : ℕ} : Monotone (parentSlot (n := n)) := by
  sorry

def catParent {n : ℕ} (c : CatChamber n) (a : Fin (n + 2)) : Fin (n + 1) :=
  parentSlot ((chosenOrder c).symm a)

theorem mem_prefix_iff {n : ℕ} (o : FineOrder n)
    (a : Fin (n + 2)) (j : Fin (n + 1)) :
    a ∈ prefixClade o j ↔ parentSlot (o.symm a) ≤ j := by
  sorry

theorem mem_clade_iff {n : ℕ} (c : CatChamber n)
    (a : Fin (n + 2)) (j : Fin (n + 1)) :
    a ∈ c.clades j ↔ catParent c a ≤ j := by
  sorry

theorem catParent_realizer {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j) (a : Fin (n + 2)) :
    catParent c a = parentSlot (o.symm a) := by
  sorry

theorem catParent_of_order {n : ℕ} (o : FineOrder n) (a : Fin (n + 2)) :
    catParent (catOfOrder o) a = parentSlot (o.symm a) := by
  sorry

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
  sorry

theorem catProfile_clocks {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j)
    (u : TimeTreeLimit.Clock (n + 1)) (hu : TimeTreeLimit.Cone u) :
    fineClocks o (catProfile c u hu) = u := by
  sorry

theorem fineClocks_cone {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (ho : InFine o h) :
    TimeTreeLimit.Cone (fineClocks o h) := by
  sorry

theorem profile_from_fine {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (ho : InFine o h) :
    catProfile (catOfOrder o) (fineClocks o h) (fineClocks_cone o h ho) = h := by
  sorry

def CatAdj {n : ℕ} (i : TimeTreeLimit.Slot (n + 1)) (c d : CatChamber n) : Prop :=
  c.clades ≠ d.clades ∧ ∀ j : Fin (n + 1), j ≠ i.lo → c.clades j = d.clades j

theorem equal_clock_of_cut_membership {n : ℕ}
    (i : TimeTreeLimit.Slot (n + 1)) (u : TimeTreeLimit.Clock (n + 1))
    (htie : u i.lo = u i.hi) (r s : Fin (n + 1))
    (hcuts : ∀ j, j ≠ i.lo → (r ≤ j ↔ s ≤ j)) : u r = u s := by
  sorry

theorem cat_facet_profile {n : ℕ} (i : TimeTreeLimit.Slot (n + 1))
    (c d : CatChamber n) (u : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) (htie : u i.lo = u i.hi) (hadj : CatAdj i c d) :
    catProfile c u hu = catProfile d u hu := by
  sorry

theorem cat_segment_cost {n : ℕ} (c : CatChamber n)
    (u v : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v) :
    fineCost (chosenOrder c) (catProfile c u hu) (catProfile c v hv) =
      TimeTreeLimit.l1 u v := by
  sorry

theorem equal_profile_sorted_clocks {n : ℕ} (h : Profile (Fin (n + 2)))
    (o p : FineOrder n) (ho : InFine o h) (hp : InFine p h) :
    fineClocks o h = fineClocks p h := by
  sorry

theorem adjacent_prefix_unchanged {n : ℕ} (o : FineOrder n)
    (r : Fin (n + 1)) (j : Fin (n + 1)) (hne : r.val ≠ j.val + 1) :
    prefixClade (swapFineOrder o r.castSucc r.succ) j = prefixClade o j := by
  sorry

theorem cat_bottom_swap {n : ℕ} (o : FineOrder n) :
    catOfOrder (swapFineOrder o 0 (0 : Fin (n + 1)).succ) = catOfOrder o := by
  sorry

def rankSwapSlot {n : ℕ} (r : Fin (n + 1)) (hr : 0 < r.val) :
    TimeTreeLimit.Slot (n + 1) :=
  ⟨r.val - 1, by have := r.isLt; omega⟩

/-- Every remaining adjacent leaf swap is exactly one ranked-caterpillar NNI. -/
theorem cat_adjacent_swap {n : ℕ} (o : FineOrder n)
    (r : Fin (n + 1)) (hr : 0 < r.val) :
    CatAdj (rankSwapSlot r hr) (catOfOrder o)
      (catOfOrder (swapFineOrder o r.castSucc r.succ)) := by
  sorry

theorem adjacent_tie_clock {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (r : Fin (n + 1)) (hr : 0 < r.val)
    (htie : h.height (o r.castSucc) = h.height (o r.succ)) :
    fineClocks o h (rankSwapSlot r hr).lo =
      fineClocks o h (rankSwapSlot r hr).hi := by
  sorry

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
  sorry

theorem zero_adjacent_tie {n : ℕ} (h : Profile (Fin (n + 2)))
    (o : FineOrder n) (ho : InFine o h) (r : Fin (n + 1))
    (htie : h.height (o r.castSucc) = h.height (o r.succ)) :
    ∃ w : TimeTreeLimit.Walk CatAdj
      (catOfOrder o, fineClocks o h)
      (catOfOrder (swapFineOrder o r.castSucc r.succ),
        fineClocks (swapFineOrder o r.castSucc r.succ) h),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
  sorry

theorem zero_tie_gallery {n : ℕ} (h : Profile (Fin (n + 2)))
    (o p : FineOrder n) (ho : InFine o h) (hp : InFine p h) :
    ∃ w : TimeTreeLimit.Walk CatAdj
      (catOfOrder o, fineClocks o h) (catOfOrder p, fineClocks p h),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 w = 0 := by
  sorry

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
  sorry

theorem lower_leftmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : v i < u i)
    (left : ∀ j, j < i → u j ≤ v j) :
    IValid (Function.update u i (u i - 1)) := by
  sorry

theorem raise_rightmost_valid {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (i : Fin N) (hi : u i < v i)
    (right : ∀ j, i < j → v j ≤ u j) :
    IValid (Function.update u i (u i + 1)) := by
  sorry

theorem lower_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : v i < u i) :
    clockSteps (Function.update u i (u i - 1)) v + 1 = clockSteps u v := by
  sorry

theorem raise_potential {N : ℕ} (u v : IClock N) (i : Fin N) (hi : u i < v i) :
    clockSteps (Function.update u i (u i + 1)) v + 1 = clockSteps u v := by
  sorry

theorem decreasing_clock_step {N : ℕ} {u v : IClock N}
    (hu : IValid u) (hv : IValid v) (hne : u ≠ v) :
    ∃ u' : IClock N, IValid u' ∧ UnitClockStep u u' ∧
      clockSteps u' v + 1 = clockSteps u v := by
  sorry

theorem integer_manhattan_expansion {N : ℕ} (u v : IClock N)
    (hu : IValid u) (hv : IValid v) :
    ∃ p : UnitClockPath u v, (unitClockLength p : ℝ) = il1 u v := by
  sorry

end

end TimeTreeLimit

/- Source module: TimeTreeLimit.Program -/
namespace TimeTreeLimit
noncomputable section

/-- The elementary algebra behind the rank-slack change of variables. -/
theorem max_translate (a b c : ℝ) : max (a+c) (b+c) = max a b + c := by
  sorry

theorem stair_embed {N : ℕ} (δ : ℝ) (u : IClock N) :
    stair δ (slack δ u) = embed δ u := by
  sorry

theorem step_clock_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (stair δ u) (stair δ v) =
      stair δ (stepClock 0 e u v) := by
  sorry

theorem step_cost_stair {N : ℕ} (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (stair δ u) (stair δ v) =
      stepCost 0 e u v + δ*eventCross e := by
  sorry

theorem execute_stair {N : ℕ} (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (stair δ u) (stair δ v) =
      (stair δ (execute 0 es u v).1,
        (execute 0 es u v).2 + δ*(crossings es : ℝ)) := by
  sorry

theorem grid_program_decomposition {N : ℕ} (δ : ℝ) (es : List (Event N))
    (u v : IClock N) :
    (execute δ es (embed δ u) (embed δ v)).2 =
      value es (slack δ u) (slack δ v) + δ*(crossings es : ℝ) := by
  sorry

theorem continuous_step_clock {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepClock δ e p.1 p.2) := by
  sorry

theorem continuous_step_cost {N : ℕ} (δ : ℝ) (e : Event N) :
    Continuous (fun p : Clock N × Clock N => stepCost δ e p.1 p.2) := by
  sorry

theorem continuous_execute {N : ℕ} (δ : ℝ) (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => execute δ es p.1 p.2) := by
  sorry

theorem continuous_value {N : ℕ} (es : List (Event N)) :
    Continuous (fun p : Clock N × Clock N => value es p.1 p.2) := by
  sorry

theorem max_scale {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    max (a*x) (a*y) = a*max x y := by
  sorry

theorem step_clock_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      fun j => a*stepClock δ e u v j := by
  sorry

theorem step_cost_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost (a*δ) e (fun j => a*u j) (fun j => a*v j) =
      a*stepCost δ e u v := by
  sorry

theorem execute_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute (a*δ) es (fun j => a*u j) (fun j => a*v j) =
      ((fun j => a*(execute δ es u v).1 j), a*(execute δ es u v).2) := by
  sorry

theorem value_scale {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (es : List (Event N)) (u v : Clock N) :
    value es (fun j => a*u j) (fun j => a*v j) = a*value es u v := by
  sorry

theorem step_clock_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepClock δ e (fun j => u j+b) (fun j => v j+b) =
      fun j => stepClock δ e u v j+b := by
  sorry

theorem step_cost_translate {N : ℕ} (b δ : ℝ) (e : Event N) (u v : Clock N) :
    stepCost δ e (fun j => u j+b) (fun j => v j+b) = stepCost δ e u v := by
  sorry

theorem execute_translate {N : ℕ} (b δ : ℝ) (es : List (Event N)) (u v : Clock N) :
    execute δ es (fun j => u j+b) (fun j => v j+b) =
      ((fun j => (execute δ es u v).1 j+b), (execute δ es u v).2) := by
  sorry

theorem value_translate {N : ℕ} (b : ℝ) (es : List (Event N)) (u v : Clock N) :
    value es (fun j => u j+b) (fun j => v j+b) = value es u v := by
  sorry

theorem max_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |max a b-max c d| ≤ ε := by
  sorry

theorem difference_close {a b c d ε : ℝ}
    (ha : |a-c| ≤ ε) (hb : |b-d| ≤ ε) :
    |(a-b)-(c-d)| ≤ 2*ε := by
  sorry

theorem step_clock_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    ∀ i, |stepClock 0 e u v i-stepClock 0 e u' v' i| ≤ ε := by
  sorry

theorem step_cost_close {N : ℕ} (e : Event N) {u v u' v' : Clock N} {ε : ℝ}
    (hε : 0 ≤ ε) (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    |stepCost 0 e u v-stepCost 0 e u' v'| ≤ 2*((N:ℝ)+1)*ε := by
  sorry

theorem execute_close {N : ℕ} (es : List (Event N))
    {u v u' v' : Clock N} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, |u i-u' i| ≤ ε) (hv : ∀ i, |v i-v' i| ≤ ε) :
    (∀ i, |(execute 0 es u v).1 i-(execute 0 es u' v').1 i| ≤ ε) ∧
    |(execute 0 es u v).2-(execute 0 es u' v').2| ≤
      2*((N:ℝ)+1)*(es.length:ℝ)*ε := by
  sorry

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
  sorry

theorem grid_value_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (es : List (Event N)) (u v : Clock N) :
    |δ*gridValue es δ u v-value es u v| ≤
      (2*((N:ℝ)+1)*(es.length:ℝ)+(crossings es:ℝ))*δ := by
  sorry

theorem grid_value_small_error {N : ℕ} (es : List (Event N)) (u v : Clock N) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ δ ≤ ε ∧ |δ*gridValue es δ u v-value es u v| ≤ ε := by
  sorry

theorem distance_eq_value {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  sorry

theorem ranked_tree_l1_value {N : ℕ} {c d : RankedChamber N}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum ChamberAdj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance ChamberAdj l1 (c,u) (d,v) = value es u v := by
  sorry

theorem grid_distance_decomposition {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {p q : IClock N} (hp : IValid p) (hq : IValid q) :
    (execute 1 es (embed 1 p) (embed 1 q)).2 =
      distance Adj l1 (c,slack 1 p) (d,slack 1 q)+(crossings es:ℝ) := by
  sorry

def centeredClock {N : ℕ} (δ : ℝ) (u : Clock N) : Clock N :=
  fun i => δ*((Int.floor (u i/δ):ℝ)+1/2)

theorem centered_clock_cone {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : Clock N} (hu : Cone u) : Cone (centeredClock δ u) := by
  sorry

theorem centered_clock_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) (i : Fin N) : |centeredClock δ u i-u i| ≤ δ/2 := by
  sorry

theorem centered_clock_l1_error {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u : Clock N) : l1 u (centeredClock δ u) ≤ (N:ℝ)*δ/2 := by
  sorry

theorem rounded_centered {N : ℕ} (δ : ℝ) (u : Clock N) :
    roundedSlack δ u = fun i => centeredClock δ u i+δ/2 := by
  sorry

theorem corrected_grid_value {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (es : List (Event N)) (u v : Clock N) :
    δ*gridValue es δ u v-δ*(crossings es:ℝ) =
      value es (centeredClock δ u) (centeredClock δ v) := by
  sorry

theorem walk_exists_from_source {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    Nonempty (Walk Adj (c,u) (d,v)) := by
  sorry

theorem corrected_grid_error {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    |δ*gridValue es δ u v-δ*(crossings es:ℝ)-distance Adj l1 (c,u) (d,v)| ≤
      (N:ℝ)*δ := by
  sorry

theorem uncorrected_grid_interval {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) {δ : ℝ} (hδ : 0 < δ) :
    ((crossings es:ℝ)-N)*δ ≤ δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ∧
    δ*gridValue es δ u v-distance Adj l1 (c,u) (d,v) ≤ ((crossings es:ℝ)+N)*δ := by
  sorry

theorem euclidean_value_certificate {N : ℕ} (hN : 0 < N) {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C}
    (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      GridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    value es u v / Real.sqrt N ≤ distance Adj l2 (c,u) (d,v) ∧
      distance Adj l2 (c,u) (d,v) ≤ value es u v := by
  sorry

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
  sorry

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
  sorry

theorem unit_clock_step_l1 {N : ℕ} {u v : IClock N} (move : UnitClockStep u v) :
    il1 u v = 1 := by
  sorry

def compressUnitGridWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    {x y} : UnitGridWalk Adj x y → GridWalk Adj x y
  | .nil c u hu => .nil c u hu
  | .time c u v hu hv _ tail => .segment c u v hu hv (compressUnitGridWalk tail)
  | .facet c d i u hu unit edge tail => .facet c d i u hu unit edge (compressUnitGridWalk tail)

theorem compressUnitGridWalk_cost {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y} (p : UnitGridWalk Adj x y) :
    gridCost (compressUnitGridWalk p) = unitGridCost p := by
  sorry

def UnitGridMinimum {N : ℕ} {C : Type*} (Adj : Slot N → C → C → Prop)
    (x y : C × IClock N) (D : ℝ) : Prop :=
  (∃ q : UnitGridWalk Adj x y, unitGridCost q = D) ∧
    ∀ q : UnitGridWalk Adj x y, D ≤ unitGridCost q

/-- Thus the only shortestness premise in the metric theorem can be the
published statement for literal unit DCT moves, with no extra macro premise. -/
theorem grid_minimum_iff_unit_minimum {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x y : C × IClock N} {D : ℝ} :
    GridMinimum Adj x y D ↔ UnitGridMinimum Adj x y D := by
  sorry

theorem distance_eq_value_from_unit {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {c d : C} (es : List (Event N))
    (source : ∀ p q : IClock N, IValid p → IValid q →
      UnitGridMinimum Adj (c,p) (d,q) ((execute 1 es (embed 1 p) (embed 1 q)).2))
    {u v : Clock N} (hu : Cone u) (hv : Cone v) :
    distance Adj l1 (c,u) (d,v) = value es u v := by
  sorry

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
  sorry

theorem raised_valid {N : ℕ} (k : Fin N) : TimeTreeLimit.IValid (raisedClock k) := by
  sorry

theorem raised_clock_unit {N : ℕ} (j : Fin N) :
    TimeTreeLimit.il1 (baselineClock N) (raisedClock j) = 1 := by
  sorry

theorem raised_differs {N : ℕ} (j : Fin N) : raisedClock j ≠ baselineClock N := by
  sorry

theorem all_clocks_necessary {N : ℕ} (queried : Finset (Fin N))
    (answer : TimeTreeLimit.IClock N → ℤ)
    (same_transcript : ∀ q, (∀ i ∈ queried, q i=baselineClock N i) →
      answer q=answer (baselineClock N))
    (correct_zero : answer (baselineClock N)=0)
    (correct_unit : ∀ j, answer (raisedClock j)=1) : queried=Finset.univ := by
  sorry

end

end CaterpillarDistance

/- Source module: CaterpillarDistance.SourceBridge -/
/-! Exact bridge from concrete prefix-clade unit moves to the profile formula.
The source input is literal discrete unit-move shortestness for the fixed
FindPath schedule, restricted using published DCT caterpillar convexity. -/
namespace CaterpillarDistance

noncomputable section

theorem catOf_chosen {n : ℕ} (c : CatChamber n) : catOfOrder (chosenOrder c)=c := by
  sorry

theorem same_profile_gallery {n : ℕ} (c d : CatChamber n)
    (u v : TimeTreeLimit.Clock (n+1)) (hu : TimeTreeLimit.Cone u)
    (hv : TimeTreeLimit.Cone v) (heq : catProfile c u hu=catProfile d v hv) :
    ∃ p : TimeTreeLimit.Walk CatAdj (c,u) (d,v),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 p=0 := by
  sorry

theorem walk_realization {n : ℕ} {x y : CatChamber n × TimeTreeLimit.Clock (n+1)}
    (p : TimeTreeLimit.Walk CatAdj x y) :
    ∀ (hx : TimeTreeLimit.Cone x.2) (hy : TimeTreeLimit.Cone y.2),
    ∃ q : FineWalk (catProfile x.1 x.2 hx) (catProfile y.1 y.2 hy),
      fineWalkCost q=TimeTreeLimit.walkCost TimeTreeLimit.l1 p := by
  sorry

theorem fine_walk_lift {n : ℕ} {h g : Profile (Fin (n+2))} (p : FineWalk h g) :
    ∀ (c d : CatChamber n) (u v : TimeTreeLimit.Clock (n+1))
      (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v),
      catProfile c u hu=h → catProfile d v hv=g →
    ∃ q : TimeTreeLimit.Walk CatAdj (c,u) (d,v),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 q=fineWalkCost p := by
  sorry

theorem cat_metric_eq_fine {n : ℕ} (c d : CatChamber n)
    (u v : TimeTreeLimit.Clock (n+1)) (hu : TimeTreeLimit.Cone u)
    (hv : TimeTreeLimit.Cone v) :
    TimeTreeLimit.distance CatAdj TimeTreeLimit.l1 (c,u) (d,v)
      = fineDistance (catProfile c u hu) (catProfile d v hv) := by
  sorry

theorem cat_metric_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (c d : CatChamber n) (u v : TimeTreeLimit.Clock (n+1))
    (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v) :
    TimeTreeLimit.distance CatAdj TimeTreeLimit.l1 (c,u) (d,v)
      = formula (catProfile c u hu) (catProfile d v hv) := by
  sorry

def dctDistance {n : ℕ} (c : CatChamber n) (p : TimeTreeLimit.IClock (n+1))
    (d : CatChamber n) (q : TimeTreeLimit.IClock (n+1)) : ℝ :=
  sInf {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
    TimeTreeLimit.unitGridCost w=r}

theorem dct_minimum_value {n : ℕ} {c d : CatChamber n}
    {p q : TimeTreeLimit.IClock (n+1)} {D : ℝ}
    (minimum : TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q) D) :
    dctDistance c p d q=D := by
  sorry

def rankedClock (n : ℕ) : TimeTreeLimit.IClock (n+1) := fun i => (i.val : ℤ)+1

theorem rankedClock_valid (n : ℕ) : TimeTreeLimit.IValid (rankedClock n) := by
  sorry

def rankedDistance {n : ℕ} (c d : CatChamber n) : ℝ :=
  dctDistance c (rankedClock n) d (rankedClock n)

def slackProfile {n : ℕ} (c : CatChamber n) (p : TimeTreeLimit.IClock (n+1))
    (hp : TimeTreeLimit.IValid p) : Profile (Fin (n+2)) :=
  catProfile c (TimeTreeLimit.slack 1 p) (TimeTreeLimit.slack_cone (by norm_num) hp)

theorem ranked_slack_profile {n : ℕ} (c d : CatChamber n) :
    slackProfile c (rankedClock n) (rankedClock_valid n)
      = slackProfile d (rankedClock n) (rankedClock_valid n) := by
  sorry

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
  sorry

theorem ranked_distance_crossings (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2)) :
    rankedDistance c d=(TimeTreeLimit.crossings es : ℝ) := by
  sorry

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
  sorry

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
  sorry

theorem sweep_raised (k s : ℕ) (u : Profile) :
    sweep k s (raised k u) = raised (k + s) u := by
  sorry

theorem raised_eq_self {k N : ℕ} {u : Profile}
    (h : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → raised k u j = u j := by
  sorry

theorem raised_monotone (r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ raised r u j := by
  sorry

theorem raised_clock_valid {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (r : ℕ) : ClockValid N (raised r u) := by
  sorry

theorem occupied_prefix {N k : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j)
    (spacing : ∀ i j, i ≤ j → j < N → u i + (j - i) ≤ u j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) (hat : u j = k + j) :
    u i = k + i := by
  sorry

theorem clear_mass (N k : ℕ) (u : Profile) :
    mass N (clearOne k u) = mass N u + charge N k u := by
  sorry

theorem sweep_mass (N k s : ℕ) (u : Profile) :
    mass N (sweep k s u) = mass N u + sweepCharge N k s u := by
  sorry

theorem raised_cost (N r : ℕ) (u : Profile) :
    (∑ j ∈ Finset.range N, (raised r u j - u j)) + mass N u =
      mass N (raised r u) := by
  sorry

theorem raised_height_bound {N m r : ℕ} {u : Profile}
    (hu : ∀ j, j < N → u j ≤ m)
    (room : r + N ≤ m + 1) :
    ∀ j, j < N → raised r u j ≤ m := by
  sorry

theorem clock_gives_timed {α : Type*} {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (t : Shape α) (ht : Ranked N t) : Timed u t := by
  sorry

theorem update_between {N i a b c : ℕ} {u : Profile}
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    ClockValid N (Function.update u i c) := by
  sorry

theorem length_block_up {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i a) (Function.update u i (a + d)) d := by
  sorry

theorem clock_path_reverse {N k : ℕ} {u v : Profile}
    (h : ClockPath N u v k) : ClockPath N v u k := by
  sorry

theorem length_block_down {N i a d : ℕ} {u : Profile} (hi : i < N)
    (ha : ClockValid N (Function.update u i a))
    (hb : ClockValid N (Function.update u i (a + d))) :
    ClockPath N (Function.update u i (a + d)) (Function.update u i a) d := by
  sorry

theorem two_representatives {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (lam : Laminar F)
    {A B D : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hD : D ∈ F)
    (hab : Disjoint A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (a ∈ D ∧ b ∈ D) ↔ A ∪ B ⊆ D := by
  sorry

theorem crossing_bound (i j : ℕ) (h : i < j) :
    j - 1 - i < j - i := by
  sorry

theorem descent_length_bound {N i : ℕ} {xs : List ℕ}
    (h : DescentRanks N i xs) : xs.length ≤ N - (i + 1) := by
  sorry

theorem phase_block_bound {N i up down cross : ℕ}
    (hi : i < N) (hu : up ≤ N - i)
    (hc : cross ≤ N - (i + 1)) (hd : down ≤ cross + 1) :
    up + down + cross ≤ phaseBudget N i := by
  sorry

theorem total_block_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, phaseBudget N i) ≤ 2 * N ^ 2 := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.Topology -/
namespace CompressedDCT

/-- Relabelling ranks cannot change a leaf cluster. -/
theorem leaves_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ) (t : Shape α) :
    leaves (mapRanks f t) = leaves t := by
  sorry

theorem lca_mapRanks {α : Type*} [DecidableEq α] (f : ℕ → ℕ)
    (a b : α) (t : Shape α) :
    lca a b (mapRanks f t) = Option.map f (lca a b t) := by
  sorry

theorem rank_crossing_lca {α : Type*} [DecidableEq α]
    {i : ℕ} {a b : α} {t : Shape α} (h : lca a b t = some (i + 1)) :
    lca a b (mapRanks (Equiv.swap i (i + 1)) t) = some i := by
  sorry

theorem nni_bags {α : Type*} (i : ℕ) (x y z : Shape α) :
    rankBag (.fork (i + 1) (.fork i x y) z) =
      rankBag (.fork (i + 1) (.fork i x z) y) ∧
    leafBag (.fork (i + 1) (.fork i x y) z) =
      leafBag (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem nni_unique {α : Type*} (i : ℕ) (x y z : Shape α)
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    Unique (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem nni_ranked {α : Type*} {N i : ℕ} {x y z : Shape α}
    (h : Ranked N (.fork (i + 1) (.fork i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem nni_crossing_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (.fork (i + 1) (.fork i x y) z) = some (i + 1) ∧
    lca a b (.fork (i + 1) (.fork i x z) y) = some i := by
  sorry

theorem nni_preserves_lower_subtree {α : Type*} {i : ℕ}
    {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (.fork (i + 1) (.fork i x y) z)) :
    Subtree s (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem subtree_mapRanks {α : Type*} (f : ℕ → ℕ) {s t : Shape α}
    (h : Subtree s t) : Subtree (mapRanks f s) (mapRanks f t) := by
  sorry

theorem mapRanks_fixed {α : Type*} (f : ℕ → ℕ) (t : Shape α)
    (h : ∀ q ∈ ranks t, f q = q) : mapRanks f t = t := by
  sorry

theorem rank_preserves_lower_subtree {α : Type*} {i : ℕ} {s t : Shape α}
    (small : ∀ q ∈ ranks s, q < i) (h : Subtree s t) :
    Subtree s (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem leaves_forkWith {α : Type*} [DecidableEq α]
    (forward : Bool) (r : ℕ) (x y : Shape α) :
    leaves (forkWith forward r x y) = leaves x ∪ leaves y := by
  sorry

theorem ranks_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    ranks (forkWith forward r x y) = insert r (ranks x ∪ ranks y) := by
  sorry

theorem rankBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    rankBag (forkWith forward r x y) = {r} + rankBag x + rankBag y := by
  sorry

theorem leafBag_forkWith {α : Type*} (forward : Bool) (r : ℕ) (x y : Shape α) :
    leafBag (forkWith forward r x y) = leafBag x + leafBag y := by
  sorry

theorem lca_comm {α : Type*} [DecidableEq α] (a b : α) (t : Shape α) :
    lca a b t = lca b a t := by
  sorry

theorem nni_oriented_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (ha : a ∈ leaves x) (hb : b ∈ leaves z)
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  sorry

theorem nni_oriented_pair_lca {α : Type*} [DecidableEq α]
    (i : ℕ) (outer inner : Bool) (x y z : Shape α) {a b : α}
    (pair : (a ∈ leaves x ∧ b ∈ leaves z) ∨ (b ∈ leaves x ∧ a ∈ leaves z))
    (hxz : Disjoint (leaves x) (leaves z))
    (hyz : Disjoint (leaves y) (leaves z)) :
    lca a b (forkWith outer (i + 1) (forkWith inner i x y) z) = some (i + 1) ∧
    lca a b (forkWith outer (i + 1) (forkWith inner i x z) y) = some i := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.GapPaths -/
namespace CompressedDCT

theorem clock_path_append {N p q : ℕ} {u v w : Profile}
    (hp : ClockPath N u v p) (hq : ClockPath N v w q) :
    ClockPath N u w (p + q) := by
  sorry

theorem suffix_clock_valid {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (k : ℕ) :
    ClockValid N (suffix N k u v) := by
  sorry

theorem suffix_block {N k : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (hk : k < N) :
    ClockPath N (suffix N (k + 1) u v) (suffix N k u v) (v k - u k) := by
  sorry

theorem suffix_path {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) :
    ClockPath N u (suffix N 0 u v)
      (∑ j ∈ Finset.range N, (v j - u j)) := by
  sorry

theorem gap_compression {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (k s : ℕ) :
    sweep k s (raised k u) = raised (k + s) u ∧
    sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) ∧
    ClockPath N (raised k u)
      (suffix N 0 (raised k u) (raised (k + s) u))
      (sweepCharge N k s (raised k u)) := by
  sorry

theorem clock_path_timed_end {α : Type*} {N k : ℕ} {u v : Profile}
    (p : ClockPath N u v k) (hu : ClockValid N u)
    (t : Shape α) (ht : Ranked N t) : Timed v t := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.Runs -/
namespace CompressedDCT

theorem leaves_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α) :
    leaves (plug c t) = leaves t ∪ outside c := by
  sorry

theorem lca_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α)
    {a b : α} (ha : a ∈ leaves t) (hb : b ∈ leaves t)
    (hao : a ∉ outside c) (hbo : b ∉ outside c) :
    lca a b (plug c t) = lca a b t := by
  sorry

theorem crossing_actual {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j k : ℕ} (h : Crossing a b s j t k) :
    j = k + 1 ∧ lca a b s = some j ∧ lca a b t = some k := by
  sorry

theorem crossing_run_count {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j i c : ℕ} (h : CrossingRun a b s j t i c) :
    j = i + c := by
  sorry

theorem actual_crossing_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N) :
    c ≤ N - (i + 1) := by
  sorry

theorem pull_event_cost {lo hi : ℕ} (h : lo < hi) :
    (hi - (lo + 1)) + 1 = hi - lo := by
  sorry

theorem actual_phase_block_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c up down : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N)
    (hu : up ≤ N - i) (hd : down ≤ c + 1) :
    up + down + c ≤ phaseBudget N i := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.SourceBridge -/
namespace CompressedDCT

/-- Strict integer ordering gives a quantitative spacing bound. -/
theorem clock_spacing {N : ℕ} {u : Profile} (hu : ClockValid N u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    u i + (j - i) ≤ u j := by
  sorry

theorem source_push_eq {N k : ℕ} {u : Profile} (hu : ClockValid N u)
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sourcePush k u j = clearOne k u j := by
  sorry

theorem clock_baseline {N : ℕ} {u : Profile} (hu : ClockValid N u) :
    ∀ j, j < N → j + 1 ≤ u j := by
  sorry

theorem target_room {N : ℕ} {r : Profile} (hr : ClockValid N r)
    {m i : ℕ} (hi : i < N) (top : ∀ j, j < N → r j ≤ m) :
    r i + (N - i) ≤ m + 1 := by
  sorry

theorem sweep_on_domain {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sweep k s u j = raised (k + s) u j := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.Assembly -/
namespace CompressedDCT

/-- Exact endpoint of repeated unit decrements on a specified raw-tree vertex. -/
theorem down_steps_closed (i d : ℕ) (u : Profile) :
    downSteps i d u = Function.update u i (u i - d) := by
  sorry

theorem general_gap_cost {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    sweepCharge N k s u =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - u j) := by
  sorry

theorem compile_event {α : Type*} (N : ℕ) (e : Event α) (st : State α)
    (ready : GoodEvent N e st) :
    sourceApply N e st = compiledApply N e st ∧
      sourceCost N e st = compiledCost N e st := by
  sorry

theorem compiled_script_exact {α : Type*} {N : ℕ}
    {es : List (Event α)} {st : State α} (ready : SourceReady N es st) :
    runCompiled N es st = runSource N es st := by
  sorry

theorem compiled_distance_transfer {α : Type*} {N d : ℕ}
    {es : List (Event α)} {st goal : State α}
    (ready : SourceReady N es st)
    (source_theorem : runSource N es st = (goal, d)) :
    runCompiled N es st = (goal, d) := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.Validity -/
/-! Legality of the raw topology operations in the full enclosing tree.
The rank-swap certificate says precisely that a vertex of rank i+1 has no
child of rank i: under Ranked, its two children must then have roots below i.
No theorem here assumes validity of the output tree. -/
namespace CompressedDCT

theorem ranks_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    ranks (mapRanks f t) = (ranks t).image f := by
  sorry

theorem bags_mapRanks {α : Type*} (f : ℕ → ℕ) (t : Shape α) :
    rankBag (mapRanks f t) = (rankBag t).map f ∧
    leafBag (mapRanks f t) = leafBag t := by
  sorry

theorem unique_mapRanks {α : Type*} (f : ℕ → ℕ)
    (hf : Function.Injective f) (t : Shape α) (h : Unique t) :
    Unique (mapRanks f t) := by
  sorry

theorem ranked_subtree {α : Type*} {N : ℕ} {s t : Shape α}
    (h : Subtree s t) (ht : Ranked N t) : Ranked N s := by
  sorry

theorem ranks_below_root {α : Type*} {N i : ℕ} (t : Shape α)
    (ht : Ranked N t) (small : RootBelow i t) :
    ∀ q ∈ ranks t, q < i := by
  sorry

theorem ranked_mapRanks {α : Type*} {N : ℕ} (f : ℕ → ℕ)
    (bound : ∀ q, q < N → f q < N) (t : Shape α)
    (ht : Ranked N t)
    (order : ∀ r x y, Subtree (.fork r x y) t →
      ∀ q ∈ ranks x ∪ ranks y, f q < f r) :
    Ranked N (mapRanks f t) := by
  sorry

theorem swap_bound {N i q : ℕ} (hi : i + 1 < N) (hq : q < N) :
    Equiv.swap i (i + 1) q < N := by
  sorry

theorem swap_strict {i q r : ℕ} (hqr : q < r)
    (excluded : ¬(q = i ∧ r = i + 1)) :
    Equiv.swap i (i + 1) q < Equiv.swap i (i + 1) r := by
  sorry

theorem rank_swap_ranked {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    Ranked N (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem no_child_rank_certificate {α : Type*} {N i : ℕ} {t : Shape α}
    (ht : Ranked N t)
    (nochild : ∀ x y z,
      ¬Subtree (.fork (i + 1) (.fork i x y) z) t ∧
      ¬Subtree (.fork (i + 1) z (.fork i x y)) t) :
    ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y := by
  sorry

theorem rank_swap_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y) :
    DCTValid N u (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem rank_swap_event {α : Type*} {N i : ℕ} {u : Profile}
    {t : Shape α} (h : DCTValid N u t) (hi : i + 1 < N)
    (noedge : ∀ x y, Subtree (.fork (i + 1) x y) t →
      RootBelow i x ∧ RootBelow i y)
    (unit : u (i + 1) = u i + 1) :
    TopologyEvent N u t (mapRanks (Equiv.swap i (i + 1)) t) := by
  sorry

theorem mem_rankBag {α : Type*} (q : ℕ) (t : Shape α) :
    q ∈ rankBag t ↔ q ∈ ranks t := by
  sorry

theorem unique_children {α : Type*} {r : ℕ} {x y : Shape α}
    (h : Unique (.fork r x y)) : Unique x ∧ Unique y := by
  sorry

theorem nni_rank_absent {α : Type*} {i : ℕ} {x y z : Shape α}
    (h : Unique (.fork (i + 1) (.fork i x y) z)) :
    i ∉ ranks z := by
  sorry

theorem nni_ranks {α : Type*} (i : ℕ) (x y z : Shape α) :
    ranks (.fork (i + 1) (.fork i x y) z) =
      ranks (.fork (i + 1) (.fork i x z) y) := by
  sorry

theorem ranks_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (h : ranks s = ranks t) : ranks (plug c s) = ranks (plug c t) := by
  sorry

theorem bags_plug_congr {α : Type*} (c : Context α) {s t : Shape α}
    (hr : rankBag s = rankBag t) (hl : leafBag s = leafBag t) :
    rankBag (plug c s) = rankBag (plug c t) ∧
    leafBag (plug c s) = leafBag (plug c t) := by
  sorry

theorem ranked_plug_inner {α : Type*} {N : ℕ} (c : Context α)
    (s : Shape α) (h : Ranked N (plug c s)) : Ranked N s := by
  sorry

theorem unique_plug_inner {α : Type*} (c : Context α) (s : Shape α)
    (h : Unique (plug c s)) : Unique s := by
  sorry

theorem ranked_plug_replace {α : Type*} {N : ℕ} (c : Context α)
    {s t : Shape α} (ht : Ranked N t) (hr : ranks s = ranks t)
    (h : Ranked N (plug c s)) : Ranked N (plug c t) := by
  sorry

theorem nni_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (c : Context α) (x y z : Shape α)
    (h : DCTValid N u (plug c (.fork (i + 1) (.fork i x y) z))) :
    DCTValid N u (plug c (.fork (i + 1) (.fork i x z) y)) := by
  sorry

theorem ranks_subset_plug {α : Type*} (c : Context α) (s : Shape α) :
    ranks s ⊆ ranks (plug c s) := by
  sorry

theorem nni_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (c : Context α) {s x y z : Shape α} (small : RootBelow i s)
    (ht : Ranked N (plug c (.fork (i + 1) (.fork i x y) z)))
    (h : Subtree s (plug c (.fork (i + 1) (.fork i x y) z))) :
    Subtree s (plug c (.fork (i + 1) (.fork i x z) y)) := by
  sorry

theorem lca_rank_mem {α : Type*} [DecidableEq α] (a b : α)
    (t : Shape α) {r : ℕ} (h : lca a b t = some r) : r ∈ ranks t := by
  sorry

theorem ranked_rank_bound {α : Type*} {N : ℕ} (t : Shape α)
    (ht : Ranked N t) {r : ℕ} (h : r ∈ ranks t) : r < N := by
  sorry

theorem ranked_fork_swap {α : Type*} (N r : ℕ) (x y : Shape α) :
    Ranked N (.fork r x y) ↔ Ranked N (.fork r y x) := by
  sorry

theorem ranked_forkWith_iff {α : Type*} (forward : Bool) (N r : ℕ)
    (x y : Shape α) :
    Ranked N (forkWith forward r x y) ↔ Ranked N (.fork r x y) := by
  sorry

theorem nni_oriented_ranked {α : Type*} {N i : ℕ} (outer inner : Bool)
    {x y z : Shape α}
    (h : Ranked N (forkWith outer (i + 1) (forkWith inner i x y) z))
    (notin : i ∉ ranks z) :
    Ranked N (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_bags {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    rankBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      rankBag (forkWith outer (i + 1) (forkWith inner i x z) y) ∧
    leafBag (forkWith outer (i + 1) (forkWith inner i x y) z) =
      leafBag (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_ranks {α : Type*} (i : ℕ) (outer inner : Bool)
    (x y z : Shape α) :
    ranks (forkWith outer (i + 1) (forkWith inner i x y) z) =
      ranks (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_context_dct_valid {α : Type*} {N i : ℕ} {u : Profile}
    (outer inner : Bool) (c : Context α) (x y z : Shape α)
    (h : DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    DCTValid N u
      (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  sorry

theorem lower_subtree_fork_iff {α : Type*} {i r : ℕ}
    {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (.fork r x y) ↔ Subtree s x ∨ Subtree s y := by
  sorry

theorem lower_subtree_forkWith_iff {α : Type*} {i r : ℕ}
    (forward : Bool) {s x y : Shape α} (small : RootBelow i s) (hr : i ≤ r) :
    Subtree s (forkWith forward r x y) ↔ Subtree s x ∨ Subtree s y := by
  sorry

theorem nni_oriented_preserves_lower_subtree {α : Type*} {i : ℕ}
    (outer inner : Bool) {s x y z : Shape α} (small : RootBelow i s)
    (h : Subtree s (forkWith outer (i + 1) (forkWith inner i x y) z)) :
    Subtree s (forkWith outer (i + 1) (forkWith inner i x z) y) := by
  sorry

theorem nni_oriented_context_preserves_lower_subtree {α : Type*} {N i : ℕ}
    (outer inner : Bool) (c : Context α) {s x y z : Shape α}
    (small : RootBelow i s)
    (ht : Ranked N (plug c (forkWith outer (i + 1) (forkWith inner i x y) z)))
    (h : Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x y) z))) :
    Subtree s (plug c (forkWith outer (i + 1) (forkWith inner i x z) y)) := by
  sorry

theorem crossing_preserves_dct_valid {α : Type*} [DecidableEq α]
    {N : ℕ} {u : Profile} {a b : α} {s t : Shape α} {j k : ℕ}
    (cross : Crossing a b s j t k) (valid : DCTValid N u s) :
    DCTValid N u t := by
  sorry

end CompressedDCT

/- Source module: CompressedDCT.Suffix -/
namespace CompressedDCT

/-- Restricting to the unprocessed suffix gives exactly a valid local clock. -/
theorem tail_clock_valid {N p : ℕ} {u : Profile} (hu : ClockValid N u) :
    ClockValid (N - p) (tailProfile p u) := by
  sorry

theorem suffix_baseline {N p k : ℕ} {u : Profile} (hu : ClockValid N u)
    (start : k ≤ u p) :
    ∀ j, j < N - p → k + j ≤ u (p + j) := by
  sorry

theorem offset_raised_ge (N p r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ offsetRaised N p r u j := by
  sorry

theorem offset_raised_prefix {N p r j : ℕ} (u : Profile) (hj : j < p) :
    offsetRaised N p r u j = u j := by
  sorry

theorem offset_raised_clock_valid {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (p r : ℕ) :
    ClockValid N (offsetRaised N p r u) := by
  sorry

theorem splice_cost {N p : ℕ} (hp : p ≤ N) (u v : Profile) :
    (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      ∑ j ∈ Finset.range (N - p), (v j - u (p + j)) := by
  sorry

theorem offset_raised_path {N p r : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N) :
    ClockPath N u (offsetRaised N p r u)
      (∑ j ∈ Finset.range (N - p),
        (raised r (tailProfile p u) j - tailProfile p u j)) := by
  sorry

theorem suffix_gap_compression {N p k s : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N)
    (lower : ∀ j, j < N - p → k + j ≤ u (p + j)) :
    splice N p u (sweep k s (tailProfile p u)) = offsetRaised N p (k + s) u ∧
    sweepCharge (N - p) k s (tailProfile p u) =
      (∑ j ∈ Finset.range (N - p),
        (raised (k + s) (tailProfile p u) j - tailProfile p u j)) ∧
    ClockPath N u (offsetRaised N p (k + s) u)
      (sweepCharge (N - p) k s (tailProfile p u)) := by
  sorry

theorem offset_raised_height {N p r m : ℕ} {u : Profile}
    (bound : ∀ j, j < N → u j ≤ m) (room : r + (N - p) ≤ m + 1) :
    ∀ j, j < N → offsetRaised N p r u j ≤ m := by
  sorry

theorem clock_path_dct_valid {α : Type*} {N k : ℕ} {u v : Profile}
    {t : Shape α} (path : ClockPath N u v k) (valid : DCTValid N u t) :
    DCTValid N v t := by
  sorry

theorem lower_clock_valid {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockValid N (Function.update u i r) := by
  sorry

theorem lower_clock_path {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i < N) (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockPath N u (Function.update u i r) (u i - r) := by
  sorry

theorem predecessor_pull {N i : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i + 1 < N) :
    ClockPath N u (Function.update u (i + 1) (u i + 1))
      (u (i + 1) - (u i + 1)) ∧
    (Function.update u (i + 1) (u i + 1)) (i + 1) =
      (Function.update u (i + 1) (u i + 1)) i + 1 := by
  sorry

end CompressedDCT
