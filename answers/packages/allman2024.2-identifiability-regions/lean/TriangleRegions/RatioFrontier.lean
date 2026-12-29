module

public import TriangleRegions.CompactRatio
public import TriangleRegions.Closure

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Cycle

variable {c : Cycle}

theorem valid.continuousAt (h : c.valid .closed) : ContinuousAt ratios c := by
  have p := h.1.P_pos
  have q := h.1.Q_pos
  have k := h.K_pos
  unfold ratios M N K P Q U V mix g x Cycle.h Cycle.k at *
  fun_prop (disch := positivity)

theorem valid.dense (h : c.valid .closed) :
    c ∈ closure {w : Cycle | w.valid .allowed} := by
  let p : Params := (c,1/2,1/2,1/2)
  have s : Params.stem .closed (1/2) := by norm_num [Params.stem,Mode.lower]
  have k : p.valid .closed := ⟨h,s,s,s⟩
  apply mem_closure_iff_frequently.mpr
  apply (continuous_fst.continuousAt (x:=p)).tendsto.frequently
  exact (mem_closure_iff_frequently.mp (Params.box_dense k.box)).mono fun _ j => j.1

theorem mirror_ratios (c : Cycle) :
    c.mirror.ratios = (c.ratios.b,c.ratios.a,c.ratios.u) := by
  obtain ⟨k,p,q,m,n⟩ := c.mirror_eq
  simp only [ratios,Ratio.a,Ratio.b,Ratio.u,k,p,q,m,n]
  rw [mul_comm c.Q c.P]
  rfl

end Cycle

namespace Ratio

variable {v : Ratio}

theorem attainable.limit (h : v.attainable .closed) :
    v ∈ closure {w : Ratio | w.attainable .allowed} := by
  obtain ⟨c,s,rfl⟩ := h
  exact mem_closure_image s.continuousAt s.dense

theorem end_limit (hv : v.valid) (b₀ : v.b = 0) (au : v.u ≤ v.a) :
    v ∈ closure {w : Ratio | w.attainable .allowed} := by
  have u := hv.1
  have y := sub_pos.mpr hv.2
  let k := 2*v.u/(v.u+v.a)
  have a := u.trans_le au
  have k₀ : 0 < k := by unfold k; positivity
  have k₁ : k ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let c : ℝ → Cycle := fun t => (v.u*t,(1-v.u)*t,1,k)
  let p := fun t => v.u+(1-v.u*t)*(1-v.u)
  let m := fun t => v.u^2*t+(1-v.u)*(1-v.u*t)^2*k+2*v.u*(1-v.u*t)
  let f : ℝ → Ratio := fun t =>
    (m t / ((c t).K*p t)-1,(c t).ratios.b,1-(1-v.u)/(p t*(c t).Q))
  have t₀ : p 0 = 1 := by unfold p; ring
  have l : (c 0).K = k := by simp [Cycle.K,Cycle.U,Cycle.V,Cycle.mix,Cycle.g,Cycle.x,
    Cycle.h,Cycle.k,c]
  have q : (c 0).Q = 1 := by simp [Cycle.Q,Cycle.g,Cycle.x,c]
  have n : (c 0).N = k := by simp [Cycle.N,Cycle.U,Cycle.V,Cycle.mix,Cycle.g,Cycle.x,
    Cycle.h,Cycle.k,c]
  have eq : f 0 = v := by
    change (m 0 / ((c 0).K*p 0)-1,(c 0).N/((c 0).K*(c 0).Q)-1,
      1-(1-v.u)/(p 0*(c 0).Q)) = (v.a,v.b,v.u)
    rw [t₀,l,q,n,b₀,mul_one,div_self k₀.ne',sub_self,one_mul,div_one,sub_sub_cancel]
    suffices m 0 / k-1 = v.a by rw [this]
    apply sub_eq_iff_eq_add.mpr
    apply (div_eq_iff k₀.ne').mpr
    unfold m k
    field_simp
    ring
  have cont : ContinuousAt f 0 := by
    have t : Continuous (fun z => (c z).K) := by
      unfold Cycle.K Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.x Cycle.h Cycle.k c
      fun_prop
    have j : Continuous (fun z => (c z).Q) := by unfold Cycle.Q Cycle.g Cycle.x c; fun_prop
    have h : Continuous (fun z => (c z).N) := by
      unfold Cycle.N Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.x Cycle.h Cycle.k c
      fun_prop
    have w : Continuous p := by unfold p; fun_prop
    have z : Continuous m := by unfold m; fun_prop
    unfold f
    change ContinuousAt (fun t =>
      (m t / ((c t).K*p t)-1,(c t).N/((c t).K*(c t).Q)-1,1-(1-v.u)/(p t*(c t).Q))) 0
    fun_prop (disch := simp [t₀,l,q,k₀.ne'])
  have toV : Tendsto f (𝓝[>] 0) (𝓝 v) := by
    rw [← eq]
    exact cont.continuousWithinAt
  apply isClosed_closure.mem_of_tendsto toV
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ)<1) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [near,eventually_mem_nhdsWithin] with t t₁ (t₀ : 0 < t)
  have h : (c t).valid .allowed :=
    ⟨⟨mul_pos u t₀,by change v.u*t < 1; nlinarith [hv.2],mul_pos y t₀,
      by change (1-v.u)*t < 1; nlinarith⟩,one_pos,sub_nonneg.mpr le_rfl,k₀,
      sub_nonneg.mpr k₁⟩
  refine subset_closure (show (f t).attainable .allowed from ⟨c t,h,?_⟩)
  have P : (c t).P = t*p t := by unfold Cycle.P Cycle.g Cycle.x c p; dsimp only; ring
  have M : (c t).M = t*m t := by
    unfold Cycle.M Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.x Cycle.h Cycle.k c m
    dsimp only
    ring
  change (_,_,1-((1-v.u)*t)/_) = _
  unfold f
  unfold b Cycle.ratios
  rw [P,M,← mul_assoc,mul_comm (c t).K,mul_assoc,
    mul_div_mul_left _ _ t₀.ne',mul_comm (1-v.u),mul_assoc t,
    mul_div_mul_left _ _ t₀.ne']

end Ratio

namespace Ratio

variable {v : Ratio}

theorem ends_iff (h : v.valid) :
    v ∈ closure {w : Ratio | w.attainable .allowed} ↔
      v.attainable .closed ∨ (v.b = 0 ∧ v.u ≤ v.a) ∨ (v.a = 0 ∧ v.u ≤ v.b) := by
  refine ⟨fun k => compact_limits k h,?_⟩
  rintro (a|⟨b,t⟩|⟨a,t⟩)
  · exact a.limit
  · exact end_limit h b t
  let w : Ratio := (v.b,v.a,v.u)
  let f : Ratio → Ratio := fun y => (y.b,y.a,y.u)
  have c : Continuous f := by unfold f Ratio.a b u; fun_prop
  have k := end_limit (v:=w) h a t
  have eq : f w = v := rfl
  have s : f '' {w : Ratio | w.attainable .allowed} ⊆
      {w : Ratio | w.attainable .allowed} := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,Cycle.mirror_valid hz,z.mirror_ratios⟩
  exact eq ▸ closure_mono s (mem_closure_image c.continuousAt k)

theorem frontier_iff (h : v.valid) :
    v ∈ frontier {w : Ratio | w.attainable .allowed} ↔
      ¬v.attainable .allowed ∧
        ((∃ r, v.feasible r .closed ∧ v.corner r) ∨
          (v.b = 0 ∧ v.u ≤ v.a) ∨ (v.a = 0 ∧ v.u ≤ v.b)) := by
  rw [frontier,open_image.interior_eq,Set.mem_sdiff,ends_iff h,mem_ofPred_eq,and_comm]
  apply and_congr_right
  intro no
  apply or_congr_left
  constructor
  · intro k
    obtain ⟨r,s⟩ := (chart _ _).mp k
    have f : ¬ v.attainable .strict := by
      intro j
      obtain ⟨t,a⟩ := (chart _ _).mp j
      exact no ((chart _ _).mpr ⟨t,a.1,a.2.1,le_of_lt a.2.2.1,a.2.2.2.1,le_of_lt a.2.2.2.2⟩)
    have z : collision v.edge r := by
      by_contra e
      exact f ((chart _ _).mpr (s.perturb e).exists)
    rcases s.1.corners z with c|e
    · exact ⟨r,s,c⟩
    obtain ⟨a,b⟩ := upper_corner s.1 e.1 e.2
    rcases le_total (v.u*r^2) 1 with w|w
    · exact (f (double_odds s.1 a b w)).elim
    exact (f (half_odds s.1 a b w)).elim
  rintro ⟨r,s,_⟩
  exact (chart _ _).mpr ⟨r,s⟩

end Ratio

end TriangleRegions
