module
public import FastMulRFSCritical.Laws

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical

variable {Ω T : Type} [Fintype Ω]

/-- A coupled observation after projection to its score difference.
The proxy records partial coverage, the leading split hits, and the tail. -/
structure Slice (Ω : Type) where
  proxy : Ω → ℝ
  partialGap : Ω → ℝ
  rivalHit : Ω → Prop
  trueHit : Ω → Prop
  tail : Ω → Prop
  fault : Ω → Prop

/-- The scale allows conditioning on admission or on observing an outgroup. -/
structure SparseLaw (μ : Law Ω) (f : Ω → ℝ) (d : Slice Ω)
    (scale mass hitR hitT tailMass error : ℝ) : Prop where
  coupling : ∀ x, ¬ d.fault x → f x = d.proxy x
  actual : ∀ x, -1 ≤ f x
  ideal : ∀ x, d.proxy x ≤ 1
  strata : ∀ x, d.partialGap x + ind (d.rivalHit x) - ind (d.trueHit x) -
    ind (d.tail x) ≤ d.proxy x
  cancel : avg μ d.partialGap = 0
  rival : avg μ (fun x => ind (d.rivalHit x)) = scale * mass * hitR
  truth : avg μ (fun x => ind (d.trueHit x)) = scale * mass * hitT
  high : avg μ (fun x => ind (d.tail x)) ≤ scale * tailMass
  bad : avg μ (fun x => ind (d.fault x)) ≤ scale * error

end FastMulRFSCritical
