module
public import Mathlib
@[expose] public noncomputable section
namespace Hybrid

def rootLoss (u v q w a : ℝ) := q/(u+a) + Real.log (u+a) + w/(v+a) + Real.log (v+a)
def energy (t s x y z w : ℝ) :=
  2*(x^2+y^2+7)/t + ((x-z)^2+(y-w)^2)/(t*(s-1)) + ((z-11)^2+w^2)/(t*s)
def logs (t s : ℝ) := 2*Real.log t + Real.log (t*(s-1)) + Real.log (t*s)
def likelihoodLoss (t s x y z w : ℝ) := energy t s x y z w + logs t s
def innerX (s : ℝ) := 11/(4*s-1)
def rootX (s : ℝ) := (2*s-1)*innerX s
def K (s : ℝ) := 14+242/(4*s-1)
def fitAge (s : ℝ) := K s / 4
def profile (t s : ℝ) := K s/t + 4*Real.log t + Real.log (s-1) + Real.log s
def valley (s : ℝ) := 4 + 4*Real.log (fitAge s) + Real.log (s-1) + Real.log s
def poly (s : ℝ) := 112*s^3-596*s^2+640*s+57

def LS (a b i c t T : ℝ) := (a-t)^2 + (b-t)^2 + (i-T+t)^2 + (c-T)^2
def age (a b i c : ℝ) := (2*a+2*b-i+c)/5
def rootAge (a b i c : ℝ) := (a+b+2*i+3*c)/5
def terminalQ (s : ℝ) := (innerX s)^2+7
def internalQ (s : ℝ) := 4*(s-1)^2*(innerX s)^2
def lastQ (s : ℝ) := 4*s^2*(innerX s)^2
def nextAge (s : ℝ) := age (terminalQ s) (terminalQ s) (internalQ s) (lastQ s)
def nextRoot (s : ℝ) := rootAge (terminalQ s) (terminalQ s) (internalQ s) (lastQ s)
def step (s : ℝ) := (661*s^2-512*s+306)/(112*s^2+186*s+7)
def factor (s : ℝ) := (325*s-95)/(112*s^2+186*s+7)

end Hybrid

namespace HybridChallenge
open Hybrid
open scoped BigOperators Topology

theorem root_obstruction (u v q w k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hq : q = k*u^2) (hw : w = k*v^2) (hls : q+w=u+v) :
    HasDerivAt (rootLoss u v q w)
      ((u+v)*(u-v)^2/(u*v*(u^2+v^2))) 0 := by
  sorry

theorem spatial_root_score (x y z : Fin 2 → ℝ) (u v : ℝ) (hu : 0<u) (hv : 0<v)
    (spatial : ∀ i, (y i-x i)/u + (y i-z i)/v = 0)
    (timeLS : (∑ i, (y i-x i)^2) + (∑ i, (y i-z i)^2) = u+v) :
    HasDerivAt (rootLoss u v (∑ i, (y i-x i)^2) (∑ i, (y i-z i)^2))
      ((u+v)*(u-v)^2/(u*v*(u^2+v^2))) 0 := by
  sorry

theorem root_stationary_iff (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u+v)*(u-v)^2/(u*v*(u^2+v^2))=0 ↔ u=v := by
  sorry

theorem two_tip_time (q t : ℝ) (hq : 0 < q) (ht : 0 < t) :
    2*q/q + 2*Real.log q ≤ 2*q/t + 2*Real.log t ∧
    (2*q/q + 2*Real.log q = 2*q/t + 2*Real.log t ↔ t=q) := by
  sorry

theorem spatial_gap (t s x y z w : ℝ) (ht : 0 < t) (hs : 1 < s) :
    energy t s x y z w = K s/t +
      2*((x-innerX s)^2+y^2)/t +
      (((x-innerX s)-(z-rootX s))^2+(y-w)^2)/(t*(s-1)) +
      ((z-rootX s)^2+w^2)/(t*s) := by
  sorry

theorem squared_lengths (s : ℝ) (hs : 1 < s) :
    (innerX s)^2 + (Real.sqrt 7)^2 = terminalQ s ∧
    (innerX s-rootX s)^2 = internalQ s ∧
    (rootX s-11)^2 = lastQ s := by
  sorry

theorem ls_gap (a b i c t T : ℝ) :
    LS a b i c t T = LS a b i c (age a b i c) (rootAge a b i c) +
      2*(t-age a b i c)^2 + ((T-rootAge a b i c)-(t-age a b i c))^2 +
      (T-rootAge a b i c)^2 := by
  sorry

theorem update (s : ℝ) (hs : 1 < s) :
    0 < nextAge s ∧ nextRoot s / nextAge s = step s := by
  sorry

theorem step_factor (s : ℝ) (hs : 1 < s) :
    step s - 3 = (s-3)*factor s ∧ 0 < factor s ∧ factor s ≤ 4/5 := by
  sorry

theorem estimates (s : ℝ) (hs : 1 < s) (n : ℕ) :
    1 < step^[n] s ∧ |step^[n] s-3| ≤ (4/5 : ℝ)^n * |s-3| := by
  sorry

theorem limit_ages (s : ℝ) (hs : 1 < s) :
    Filter.Tendsto (fun n => step^[n] s) Filter.atTop (𝓝 3) ∧
    Filter.Tendsto (fun n => nextAge (step^[n] s)) Filter.atTop (𝓝 (52/5)) ∧
    Filter.Tendsto (fun n => nextRoot (step^[n] s)) Filter.atTop (𝓝 (156/5)) := by
  sorry

theorem limit_not_stationary :
    HasDerivAt (fun a => profile ((52/5)*Real.exp a) 3) (7/13) 0 := by
  sorry

theorem scale_optimum (t s : ℝ) (ht : 0 < t) (hs : 1 < s) :
    valley s ≤ profile t s ∧ (valley s = profile t s ↔ t=fitAge s) := by
  sorry

theorem profile_decomposition (t s x y z w : ℝ) (ht : 0 < t) (hs : 1 < s) :
    profile t s ≤ likelihoodLoss t s x y z w ∧
    (profile t s = likelihoodLoss t s x y z w ↔
      x=innerX s ∧ y=0 ∧ z=rootX s ∧ w=0) := by
  sorry

theorem valley_slope (s : ℝ) (hs : 1 < s) :
    HasDerivAt valley (poly s/(s*(s-1)*(14*s+57)*(4*s-1))) s := by
  sorry

theorem peak_ratio :
    ∃ r ∈ Set.Ioo (3:ℝ) 4, poly r=0 ∧
      ∀ s ∈ Set.Icc (3:ℝ) 4, s ≠ r → valley r < valley s := by
  sorry

theorem interior_peak :
    ∃ r ∈ Set.Ioo (3:ℝ) 4, poly r=0 ∧
      ∀ t s x y z w : ℝ, 0<t → s ∈ Set.Icc (3:ℝ) 4 →
      ¬(s=r ∧ t=fitAge r ∧ x=innerX r ∧ y=0 ∧ z=rootX r ∧ w=0) →
      likelihoodLoss (fitAge r) r (innerX r) 0 (rootX r) 0 <
      likelihoodLoss t s x y z w := by
  sorry

theorem leaves_peak (r : ℝ) (hr : 3 < r) : step r < r ∧ 3 < step r := by
  sorry

theorem weighted_direction {E V : Type} [Fintype E] [Fintype V]
    (B : E → V → ℝ) (v : V → ℝ) (u q : E → ℝ)
    (normal : ∀ j, ∑ e, B e j * ((∑ i, B e i*v i)+u e-q e)/u e^2 = 0) :
    ∑ e, (u e-q e)/u e^2*(∑ i, B e i*v i) =
      -∑ e, ((∑ i, B e i*v i)/u e)^2 := by
  sorry

theorem weighted_stationary_iff {E V : Type} [Fintype E] [Fintype V]
    (B : E → V → ℝ) (u q : E → ℝ) :
    (∀ j, ∑ e, B e j * ((∑ i, B e i*(0:ℝ))+u e-q e)/u e^2 = 0) ↔
    (∀ j, ∑ e, B e j*(u e-q e)/u e^2 = 0) := by
  sorry

theorem weighted_slope {E V : Type} [Fintype E] [Fintype V]
    (B : E → V → ℝ) (v : V → ℝ) (u q : E → ℝ) (hu : ∀ e, 0 < u e)
    (normal : ∀ j, ∑ e, B e j * ((∑ i, B e i*v i)+u e-q e)/u e^2 = 0) :
    let z := fun e => ∑ i, B e i*v i
    HasDerivAt (fun a : ℝ => ∑ e, (q e/(u e+a*z e)+Real.log (u e+a*z e)))
      (-∑ e, (z e/u e)^2) 0 := by
  sorry

theorem small_descent {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) (hneg : d<0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), f a < f 0 := by
  sorry

end HybridChallenge
