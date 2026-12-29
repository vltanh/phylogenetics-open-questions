module

public import CorrelatedToB.Expansion

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical
open MeasureTheory

variable {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace K]

theorem urn_expansion {P R : Type*} [Fintype P] [Fintype R] [DecidableEq P]
    {ρ : K → ℝ} (hc : Continuous ρ) (hr : ∀ k, 0 ≤ ρ k)
    {γ : W → P → ℝ} (hγ : ∀ e, AnalyticOnNhd ℝ (fun x => γ x e) Set.univ)
    (a : R → P) :
    Expansion (fun x t => allocationWeight (ρ t) (γ x) a) := by
  unfold allocationWeight
  simp_rw [div_eq_mul_inv]
  refine expand_mul (expand_mul (draw_only ?_) ?_) (draw_only ?_)
  · exact (continuous_const.sub hc).pow _
  · refine expand_prod _ fun e _ => expand_mul (param_only (hγ e)) ?_
    refine expand_prod _ fun j _ => Expansion.add ?_ (draw_only (hc.mul continuous_const))
    exact expand_mul (draw_only (continuous_const.sub hc)) (param_only (hγ e))
  refine Continuous.inv₀ (continuous_finsetProd _ fun _ _ =>
    (continuous_const.sub hc).add (hc.mul continuous_const)) ?_
  exact fun t => (prod_pos fun i hi => urn_denominator_pos (hr t) (mem_Ico.mp hi).1).ne'

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  (N : RootedNetwork V E X) {r : K → V → ℝ}

/-- `lem:kernel` The history sum has a finite expansion in network and latent parameters. -/
theorem distribution_expansion (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    {θ : W → MetricData E}
    (hl : ∀ e, AnalyticOnNhd ℝ (fun x => (θ x).length e) Set.univ)
    (hγ : ∀ e, AnalyticOnNhd ℝ (fun x => (θ x).inheritance e) Set.univ)
    (G : Finset (Finset X)) :
    Expansion (fun x k => localDist N (θ x) (r k) G) := by
  unfold localDist localHistory
  refine expand_sum _ fun bot _ => expand_sum _ fun top _ =>
    expand_mul (expand_mul ?_ ?_) (param_only analyticOnNhd_const)
  · refine expand_prod _ fun v _ => ?_
    unfold allocationFactor
    refine expand_sum _ fun a _ => ?_
    by_cases h : ∀ e : {e // N.graph.target e = v},
        bot e.val = forestBelow (arrivingForest N top v) ((univ.filter fun u => a u = e).image Subtype.val)
    · simp_rw [ite_eq_left h]
      exact urn_expansion (hc v) (fun k => (hr k v).1)
        (γ := fun x e => (θ x).inheritance e.val) (fun e => hγ e.val) a
    simp_rw [ite_eq_right h]
    exact param_only analyticOnNhd_const
  exact param_only (Finset.analyticOnNhd_fun_prod _ fun e _ =>
    analyticOnNhd_kingmanTransition (hl e) _ _)

end CorrelatedToB
