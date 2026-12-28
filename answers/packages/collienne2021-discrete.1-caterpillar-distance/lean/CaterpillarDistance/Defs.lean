import Mathlib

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
