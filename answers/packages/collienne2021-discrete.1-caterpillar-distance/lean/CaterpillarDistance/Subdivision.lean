import CaterpillarDistance.Atlas
import CaterpillarDistance.Upper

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
