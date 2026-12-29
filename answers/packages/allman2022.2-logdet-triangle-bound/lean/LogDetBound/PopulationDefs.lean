module

public import LogDetBound.DrawDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- A merger if both lineages enter the same population stretch. -/
structure Opportunity (lo hi : ℝ) where
  hit : Option ℝ
  window : ∀ t, hit = some t → lo ≤ t ∧ t ≤ hi

def attempt {lo hi : ℝ} (a : Opportunity lo hi) (fallback : ℝ) : ℝ :=
  a.hit.getD fallback

/-- A realized genealogy experiment before the choice of hybrid parents.
Ages run backward from the tips. A lower arm can have length zero. -/
structure PathSample (ι : Type*) [Fintype ι] where
  rate : Rate ι
  γ : ℝ
  probability : 0 ≤ γ
  complement : γ ≤ 1
  clock : ℝ → ℝ
  starts : clock 0 = 0
  increasing : StrictMono clock
  split : ℝ
  hybrid : ℝ
  side : ℝ
  top : ℝ
  tail : ℝ
  divergence : 0 < split
  toHybrid : split ≤ hybrid
  toSide : hybrid ≤ side
  toTop : side ≤ top
  toTail : top ≤ tail
  stem : Opportunity split hybrid
  upper : Opportunity hybrid top
  lower : Opportunity hybrid side
  shared : Opportunity side top

/-- One hybrid choice for a cross pair. -/
def crossMerger (u : PathSample ι) (i : Bool) : ℝ :=
  if i then attempt u.shared u.tail else u.tail

/-- A merger on the stem takes precedence over all hybrid routes. -/
def sisterMerger (u : PathSample ι) (i j : Bool) : ℝ :=
  attempt u.stem (if i = j then
    if i then attempt u.lower (attempt u.shared u.tail) else attempt u.upper u.tail
    else u.tail)

def pathSister (u : PathSample ι) : Mat ι :=
  ∑ i : Bool, ∑ j : Bool, (choice u.γ i * choice u.γ j) •
    pairSite u.rate (u.clock (sisterMerger u i j))

def pathCross (u : PathSample ι) : Mat ι :=
  ∑ i : Bool, choice u.γ i • pairSite u.rate (u.clock (crossMerger u i))

def pathSites (μ : Measure Ω) (u : Ω → PathSample ι) : Mat ι :=
  average μ (fun ω => pathSister (u ω))

def pathOutside (μ : Measure Ω) (u : Ω → PathSample ι) : Mat ι :=
  average μ (fun ω => pathCross (u ω))

def pathMarginal (μ : Measure Ω) (u : Ω → PathSample ι) (i : ι) : ℝ :=
  ∫ ω, (u ω).rate.π i ∂μ

end

end LogDetBound
