module
public import PairBands.Bounds
public noncomputable section

namespace PairBandsChallenge
open PairBands
open scoped BigOperators

theorem weak_duality {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (z : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain z) :
    (∑ h, x h * gain h) ≤ ∑ e, z e :=
  PairBands.weak_duality block gain x z hx hz

theorem scalar_cap {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ)
    (e : E) (U : ℝ) (away : ∀ h, e ∉ block h)
    (hx : Packed block x) (hz : Covers block gain (fun f => c f-p f))
    (budget : ∑ f, c f ≤ U) :
    c e ≤ U - (∑ f ∈ Finset.univ.erase e, p f) - ∑ h, x h*gain h :=
  PairBands.scalar_cap block gain x p c e U away hx hz budget

theorem cell_bound {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain (fun e => c e-p e)) :
    (∑ e, p e) + (∑ h, x h*gain h) ≤ ∑ e, c e :=
  PairBands.cell_bound block gain x p c hx hz

theorem exclusion {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ) (U : ℝ)
    (hx : Packed block x) (hz : Covers block gain (fun e => c e-p e))
    (strict : U < (∑ e, p e) + ∑ h, x h*gain h) : U < ∑ e, c e :=
  PairBands.exclusion block gain x p c U hx hz strict

theorem optimal_certificate {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (z : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain z)
    (equal : (∑ h, x h*gain h) = ∑ e, z e) :
    (∀ x' : H → ℝ, Packed block x' → (∑ h, x' h*gain h) ≤ ∑ h, x h*gain h) ∧
    (∀ z' : E → ℝ, Covers block gain z' → (∑ e, z e) ≤ ∑ e, z' e) :=
  PairBands.optimal_certificate block gain x z hx hz equal

theorem prefix_suffix («prefix» suffix : Set ℝ) (a b : ℝ)
    (ha : IsLeast «prefix» a) (hb : IsLeast suffix b) :
    IsLeast {x : ℝ | ∃ u ∈ «prefix», ∃ v ∈ suffix, x=u+v} (a+b) :=
  PairBands.prefix_suffix «prefix» suffix a b ha hb

theorem scalar_instance : optimum [[false],[true],[false,false],[false,true]] = some 8 ∧
    optimum [[false],[true],[false,true]] = some 4 ∧
    optimum [[false],[false,false]] = some 1 :=
  PairBands.scalar_instance

theorem cell_instance :
    let w := [[false],[true],[false,true],[false,true,false]]
    let triple := [[false],[false,true],[false,true,false]]
    let pair := [[false],[false,true,false]]
    optimum w = some 9 ∧ via w 0 3 0 1 = some 10 ∧ optimum triple = some 4 ∧
      via triple 0 2 0 1 = some 6 ∧ optimum pair = some 2 ∧ via pair 0 1 0 1 = some 2 :=
  PairBands.cell_instance

theorem fractional_gap (x y z : ℝ) (hxy : x+y≤1) (hxz : x+z≤1) (hyz : y+z≤1) :
    x+y+z≤3/2 ∧ (1/2:ℝ)+1/2+1/2=3/2 :=
  PairBands.fractional_gap x y z hxy hxz hyz

end PairBandsChallenge
