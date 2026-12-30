module

public import LocusQuartets.Increment
public import LocusQuartets.Classification

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology Set

namespace Rates

variable {p : Rates} {g : Curve} {agg : Bool}

def drift (p : Rates) (agg : Bool) := 2 * (p.coal + p.birth * upperBias agg)

theorem drift_pos (p : Rates) (agg : Bool) : 0 < p.drift agg := p.signal_pos agg

theorem increments (p : Rates) (g : Curve) (u : Extension) (hs : p.fullLoad u ≤ 1/128) :
    (p.response g u.t (u.a+u.d) - p.response g u.t u.a) / u.d =
      p.increment g u 0 + p.increment g u 1 + ∑' j, p.increment g u (j+2) := by
  have hsum (s : ℝ) (hx : 0 < span u.t s) (hl : p.rate * span u.t s ≤ 1/128) :
      Summable (fun k => p.mass u.t s k * (g u.t s k).run id) :=
    (proposal_tail (mul_pos p.rate_pos hx).le (hl.trans (by norm_num)) _
      (fun k => (g u.t s k).bound)).1
  have ha := hsum _ u.span_pos ((p.old_le u).trans hs)
  have hb := hsum _ u.total_pos hs
  have h : Summable (p.increment g u) := (hb.sub ha).div_const _
  unfold response
  rw [← hb.tsum_sub ha,← tsum_div_const]
  change (∑' k, p.increment g u k) = _
  rw [← h.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]

theorem Extends.slope (h : p.Extends agg g) :
    Tendsto (fun u => (p.response g u.t (u.a+u.d) - p.response g u.t u.a) / u.d)
      wedge (𝓝 (p.drift agg)) := by
  have small : ∀ᶠ u in wedge, p.fullLoad u ≤ 1/128 :=
    ((tendsto_order.mp p.fullLoad_limit).2 (1/128) (by norm_num)).mono fun _ he => he.le
  have ht := tendsto_tsum_of_dominated_convergence (f := fun u j => p.increment g u (j+2))
    (g := fun _ => 0) p.estimate_sum h.higher (small.mono fun u hu j => by
      rw [Real.norm_eq_abs]
      exact (h.estimate u (j+2) (by omega)).trans
        (p.estimate_monotone _ (p.fullLoad_pos u).le hu))
  have hp := (h.none.add h.first).add ht
  rw [tsum_zero,add_zero,show 2*p.coal + 2*p.birth*upperBias agg = p.drift agg by
    unfold drift; ring] at hp
  exact hp.congr' (small.mono fun u hu => (p.increments g u hu).symm)

end Rates

/-- The slope limit at the vertex of the wedge holds uniformly for
all subintervals of the permitted central span. -/
def Secants (F : ℝ → ℝ → ℝ) (b : ℝ) :=
  Tendsto (fun u => (F u.t (u.a+u.d) - F u.t u.a) / u.d) wedge (𝓝 b)

namespace Secants

variable {F : ℝ → ℝ → ℝ} {b : ℝ}

theorem bounds (h : Secants F b) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, ∀ x y, 0 ≤ x → x < y → y ≤ t →
      0 < F t y - F t x ∧ F t y - F t x < (b+1)*(y-x) := by
  have h₀ := (tendsto_order.mp h).1 0 hb
  have h₁ := (tendsto_order.mp h).2 (b+1) (by linarith)
  filter_upwards [eventually_comap.mp (h₀.and h₁)] with t he
  intro x y hx hxy hy
  let u : Extension := ⟨t,x,y-x,by linarith,hx,sub_pos.mpr hxy,by linarith⟩
  obtain ⟨ha,hb⟩ := he u rfl
  simp only [u,add_sub_cancel] at ha hb
  exact ⟨by simpa using (lt_div_iff₀ (sub_pos.mpr hxy)).mp ha,
    (div_lt_iff₀ (sub_pos.mpr hxy)).mp hb⟩

theorem regular (h : Secants F b) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] 0, StrictMonoOn (F t) (Icc 0 t) ∧ ContinuousOn (F t) (Icc 0 t) := by
  filter_upwards [h.bounds hb] with t he
  refine ⟨fun x hx y hy hxy => sub_pos.mp (he x y hx.1 hxy hy.2).1, ?_⟩
  let k : NNReal := ⟨b+1,by linarith⟩
  apply LipschitzOnWith.continuousOn (K:=k)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  have step (x : ℝ) (hx : x ∈ Icc 0 t) (y : ℝ) (hy : y ∈ Icc 0 t) (hxy : x < y) :
      dist (F t y) (F t x) ≤ (k:ℝ) * dist y x := by
    obtain ⟨h₁,h₂⟩ := he x y hx.1 hxy hy.2
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos h₁,abs_of_pos (sub_pos.mpr hxy)]
    exact h₂.le
  intro x hx y hy
  rcases lt_trichotomy x y with he | rfl | he
  · rw [dist_comm, dist_comm x y]
    exact step x hx y hy he
  · simp
  · exact step y hy x hx he

end Secants

end LocusQuartets
