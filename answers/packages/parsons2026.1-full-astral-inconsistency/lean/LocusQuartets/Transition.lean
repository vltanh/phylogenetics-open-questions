module

public import LocusQuartets.Boundary

@[expose] public noncomputable section

namespace LocusQuartets.Rates

open Filter Topology

/-- The response for the true split against the cherry grouping.
The reference length leaves a rapid initial radiation at each t. -/
def Calibrated (p : Rates) (agg : Bool) (g : Curve) :=
  p.Extends agg g ∧ ∀ t, 0 < t → ∃ d, ∀ k f,
    p.mass t (2*t^3) k * (g t (2*t^3) k).run f =
      p.stratum t agg (.transversal ⟨true,false,true,false⟩ .xy) d f k

variable {p : Rates} {agg : Bool} {g : Curve}

theorem Calibrated.start (h : p.Calibrated agg g) (hp : p.u = 0) :
    Leading 2 (fun t => p.response g t (2*t^3)) (-(p.birth^2 * bias agg)) := by
  choose! d hd using h.2
  have ha := p.cross_leading agg d ⟨true,false,true,false⟩ .xy
  rw [show p.crossTerm agg ⟨true,false,true,false⟩ .xy = -(p.birth^2 * bias agg) by
    norm_num [crossTerm,hp,Profile.preference]] at ha
  unfold Leading at *
  apply ha.congr'
  filter_upwards [time_pos] with t ht
  exact congrArg (fun x => x/t^2) (tsum_congr fun k => (hd t ht k id).symm)

theorem Calibrated.boundary (h : p.Calibrated agg g) (hp : p.u = 0) :
    ∃ q : ℝ → ℝ, Leading 2 q (p.threshold agg) ∧
      ∀ᶠ t in 𝓝[>] 0, Crossing (p.response g) q t :=
  Secants.exact_boundary h.1.slope (p.bias_mass_pos agg) (p.drift_pos agg) (h.start hp)

theorem Calibrated.ordered {f : Curve} (hl : p.Calibrated true g)
    (hr : p.Calibrated false f) (hp : p.u = 0) :
    ∃ q r : ℝ → ℝ, Leading 2 q (p.threshold true) ∧ Leading 2 r (p.threshold false) ∧
      ∀ᶠ t in 𝓝[>] 0, q t < r t ∧ Crossing (p.response g) q t ∧ Crossing (p.response f) r t := by
  obtain ⟨q,hq,h₁⟩ := hl.boundary hp
  obtain ⟨r,hr,h₂⟩ := hr.boundary hp
  refine ⟨q,r,hq,hr,?_⟩
  have hh := (hr.sub hq).eventually_pos (sub_pos.mpr p.threshold_order)
  filter_upwards [h₁,h₂,hh] with t hq hr h
  exact ⟨sub_pos.mp h,hq,hr⟩

/-- The two mixed topologies have equal score at zero central length
by exchange of the two singleton species. -/
theorem Extends.against_other (h : p.Extends agg g)
    (swap : ∀ t, 0 < t → ∀ k f, (g t 0 k).run f = (g t 0 k).run (fun x => f (-x))) :
    ∀ᶠ t in 𝓝[>] 0, ∀ s, 0 < s → s ≤ t → 0 < p.response g t s := by
  have hv : Secants (p.response g) (p.drift agg) := h.slope
  filter_upwards [time_pos,hv.regular (p.drift_pos agg)] with t ht hr
  have he : p.response g t 0 = 0 := by
    unfold response
    suffices hv : ∀ k, p.mass t 0 k * (g t 0 k).run id = 0 by simp [hv]
    intro k
    have hh := swap t ht k id
    simp only [Menu.run,id_eq,mul_neg,Finset.sum_neg_distrib] at hh
    rw [Menu.run]
    simp only [id_eq]
    exact mul_eq_zero_of_right _ (by linarith)
  intro s hs hst
  exact he ▸ hr.1 (Set.left_mem_Icc.mpr ht.le) ⟨hs.le,hst⟩ hs

end LocusQuartets.Rates
