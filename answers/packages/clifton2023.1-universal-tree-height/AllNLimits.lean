module
public import AllNSize
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace UniversalHeight.AllN
open Filter Topology

/-- Relative leaf count of the explicit height-optimal host. -/
noncomputable def ratio (n:ℕ):ℝ:=(count n:ℝ)/(n:ℝ)^2

private noncomputable def comparison (a:ℝ) (n:ℕ):ℝ:=
  a*(1+1/(n:ℝ))^2+(1/3)*(1/(n:ℝ))^2

private theorem comparison_tends (a:ℝ):Tendsto (comparison a) atTop (𝓝 a):=by
  have t:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have s: Tendsto (fun n:ℕ=>1+1/(n:ℝ)) atTop (𝓝 ((1:ℝ)+0)):=t.const_add 1
  have e:Tendsto (comparison a) atTop (𝓝 (a*((1:ℝ)+0)^2+(1/3:ℝ)*0^2)):=
    ((s.pow 2).const_mul a).add ((t.pow 2).const_mul (1/3:ℝ))
  simpa using e

private theorem lower_envelope (n:ℕ) (hn:0<n):1/6≤ratio n:=by
  have bounds:= (envelopes n hn).1
  have hi:((n:ℝ)+1)^2+2≤6*(count n:ℝ):=by exact_mod_cast bounds
  have nz:(0:ℝ)<n:=by exact_mod_cast hn
  unfold ratio;apply (le_div_iff₀ (sq_pos_of_pos nz)).mpr
  nlinarith only [hi,nz.le]

private theorem upper_envelope (n:ℕ) (hn:0<n):ratio n≤comparison (3/16) n:=by
  have bounds:48*(count n:ℝ)≤9*((n:ℝ)+1)^2+16:=by exact_mod_cast (envelopes n hn).2
  have nz:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold ratio comparison
  field_simp [nz];nlinarith only [bounds]

private theorem ratio_bounded : IsBoundedUnder (·≤·) atTop ratio :=by
  obtain ⟨b,hb⟩:=(comparison_tends (3/16)).isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a:=b)
  filter_upwards [show ∀ᶠ n:ℕ in atTop,comparison (3/16) n≤b from hb,eventually_ge_atTop 1] with n hn hi
  exact (upper_envelope n hi).trans hn

private theorem ratio_nonnegative : IsBoundedUnder (·≥·) atTop ratio :=
  isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall (fun n=>by unfold ratio;positivity))

private def loIndex (h:ℕ):=2^(h+1)-1

private theorem loIndex_large (h:ℕ):h<loIndex h:=by
  have lt:=Nat.lt_two_pow_self (n:=h+1);unfold loIndex;omega

private theorem loIndex_formula (h:ℕ):ratio (loIndex h)=comparison (1/6) (loIndex h):=by
  let n:=loIndex h
  have big:=loIndex_large h
  have positive:0<n:=by omega
  have nonzero:(n:ℝ)≠0:=by exact_mod_cast positive.ne'
  have exp (h:ℕ):(2^(h+1):ℕ)^2=4^(h+1):=by rw [←pow_mul,pow_mul'];norm_num
  have eq:n+1=2^(h+1):=by dsimp [n,loIndex];have:=Nat.two_pow_pos (h+1);omega
  have size:6*count n=(n+1)^2+2:=by
    rw [eq,exp];exact endpoint h
  have realSize:6*(count n:ℝ)=((n:ℝ)+1)^2+2:=by exact_mod_cast size
  change (count n:ℝ)/(n:ℝ)^2=(1/6)*(1+1/(n:ℝ))^2+(1/3)*(1/(n:ℝ))^2
  field_simp [nonzero];nlinarith only [realSize]

/-- The lower limit along the dyadic endpoints 2^(h+1)-1 is attained by the
quadratic coefficient 1/6. -/
theorem ratio_liminf : liminf ratio atTop=1/6:=by
  have cofinal:Tendsto loIndex atTop atTop:=
    tendsto_atTop_mono (f:=id) (fun h=>(loIndex_large h).le) tendsto_id
  apply le_antisymm
  · apply liminf_le_of_le ratio_nonnegative
    intro b hb
    apply ge_of_tendsto ((comparison_tends (1/6)).comp cofinal)
    filter_upwards [cofinal.eventually hb] with h lower
    simpa only [Function.comp_apply,←loIndex_formula] using lower
  · apply le_liminf_of_le ratio_bounded.isCoboundedUnder_ge
    exact (eventually_ge_atTop 1).mono (fun n hn=>lower_envelope n hn)

private def hiIndex (h:ℕ):=4*2^(h+1)/3

private theorem hiIndex_bounds (h:ℕ):h<hiIndex h ∧ 3/16≤ratio (hiIndex h):=by
  let L:=2^(h+1)
  let n:=hiIndex h
  have floor:n=4*L/3:=rfl
  have large: h+1<L:=Nat.lt_two_pow_self
  have powpos:2≤L:=by dsimp [L];rw [pow_succ];have:=Nat.two_pow_pos h;omega
  have nlo:L≤n:=by omega
  have lo:L≤n+1:=by omega
  have hi:n+1≤2^((h+1)+1):=by rw [pow_succ (2:ℕ) (h+1)]; change n+1≤L*2;omega
  have size:=exact_count n h lo hi
  have square:(4:ℕ)^(h+1)=L^2:=by dsimp [L];rw [←pow_mul,pow_mul'];norm_num
  have difference:n+1-L+L=n+1:=Nat.sub_add_cancel lo
  have double:L=2^h*2:=pow_succ ..
  have zsize:6*count n=L^2+2+3*(n+1-L)*L:=by rw [size,square];simp only [show 3*(n+1-L)*L = 6*(n+1-L)*2^h by rw [double];ring];rfl
  have reals:6*(count n:ℝ)=(L:ℝ)^2+2+3*((n:ℝ)+1-L)*L:=by
    have hs:=congrArg (fun a:ℕ=>(a:ℝ)) zsize
    push_cast [Nat.cast_sub lo] at hs;exact hs
  have lq:0≤3*((n:ℝ)+1)-4*L:= by exact sub_nonneg.mpr (by exact_mod_cast (show 4*L≤3*(n+1) by omega))
  have uq:3*((n:ℝ)+1)-4*L≤3:=by
    have b:(3:ℝ)*n≤4*L:=by exact_mod_cast (show 3*n≤4*L by omega)
    linarith only [b]
  have npos:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  refine ⟨by omega,?_⟩
  change 3/16≤(count n:ℝ)/(n:ℝ)^2
  apply (le_div_iff₀ (sq_pos_of_pos npos)).mpr
  nlinarith only [reals,npos.le,mul_nonneg (sub_nonneg.mpr uq) (by linarith only [lq] : 0≤3+(3*((n:ℝ)+1)-4*L))]

/-- The upper limit is attained near the point (n+1)/2^(h+1)=4/3 on
each interpolation interval. -/
theorem ratio_limsup : limsup ratio atTop=3/16:=by
  apply le_antisymm
  · rw [←(comparison_tends (3/16)).limsup_eq]
    apply limsup_le_limsup (hu:=ratio_nonnegative.isCoboundedUnder_le) (hv:=(comparison_tends _).isBoundedUnder_le)
    exact (eventually_ge_atTop 1).mono (fun n hn=>upper_envelope n hn)
  · apply le_limsup_of_frequently_le _ ratio_bounded
    exact frequently_atTop.mpr (fun h=>⟨hiIndex h,(hiIndex_bounds h).1.le,(hiIndex_bounds h).2⟩)

end UniversalHeight.AllN
