module
public import Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace FitchExtremum.Dyadic
open Profiles Real Filter
open scoped Topology goldenRatio

noncomputable def normalized {α:Type*} [Fintype α] (a:α) (n:ℕ) := (extremum a n:ℝ)/(n:ℝ)^exponent
noncomputable def chordFactor (θ:ℝ) := ((1-θ)+θ*φ)/(1+θ)^exponent

theorem constant_pos : 0<constant := by unfold constant;positivity

private theorem fib_upper (j:ℕ) : (Nat.fib (j+2):ℝ)≤constant*φ^j+1/Real.sqrt 5 := by
  have g: |ψ|≤1 := (abs_le.mpr ⟨neg_one_lt_goldenConj.le,goldenConj_neg.le.trans zero_le_one⟩)
  have p: |ψ|^(j+2)≤1 :=pow_le_one₀ (abs_nonneg ψ) g
  rw [←abs_pow] at p
  have neg: -1≤ψ^(j+2):=(abs_le.mp p).1
  rw [coe_fib_eq,pow_add];unfold constant
  have h:Real.sqrt 5>0:=by positivity
  field_simp
  linarith only [neg]

variable {α:Type*} [Fintype α] [DecidableEq α]

theorem phase_envelope (a:α) (hr:Fintype.card α=2) (n j:ℕ) (hn:0<n) (θ:ℝ)
    (lo:0≤θ) (hi:θ≤1) (sz:(n:ℝ)=(1+θ)*2^j) :
    (extremum a n:ℝ) ≤ constant*φ^j*((1-θ)+θ*φ)+1/Real.sqrt 5 := by
  have b:=interpolation a hr n j hn θ sz
  have bl:=mul_le_mul_of_nonneg_left (fib_upper j) (sub_nonneg.mpr hi)
  have br:=mul_le_mul_of_nonneg_left (fib_upper (j+1)) lo
  change θ*(Nat.fib (j+3):ℝ)≤θ*(constant*φ^(j+1)+1/Real.sqrt 5) at br
  rw [pow_succ] at br;nlinarith only [b,bl,br]

theorem global_envelope (a:α) (hr:Fintype.card α=2) (n:ℕ) (hn:0<n) :
    (extremum a n:ℝ)≤constant*(n:ℝ)^exponent+1/Real.sqrt 5 := by
  let j:=n.log2
  have base:0<(2:ℝ)^j:=by positivity
  have lower:(2:ℝ)^j≤n:=by exact_mod_cast Nat.log2_self_le hn.ne'
  have upper:(n:ℝ)<2*(2:ℝ)^j:=by exact_mod_cast (show n<2*2^j by rw [mul_comm,←pow_succ];exact Nat.lt_log2_self)
  let θ:ℝ:=n/2^j-1
  have lo:0≤θ:=by dsimp [θ];have:1≤n/(2:ℝ)^j:=(le_div_iff₀ base).mpr (by simpa using lower);linarith
  have hi:θ≤1:=by dsimp [θ];have:(n:ℝ)/2^j<2:=(div_lt_iff₀ base).mpr upper;linarith
  have sz:(n:ℝ)=(1+θ)*2^j:=by dsimp [θ];field_simp;ring
  have a0:=phase_envelope a hr n j hn θ lo hi sz
  have ps:(n:ℝ)^exponent=(1+θ)^exponent*φ^j:=by rw [sz,Real.mul_rpow (by linarith) base.le,power_scale]
  rw [ps]
  have cc:=mul_le_mul_of_nonneg_left (chord_le lo hi) (mul_nonneg constant_pos.le (pow_nonneg goldenRatio_pos.le j))
  nlinarith only [a0,cc]

private theorem decay : Tendsto (fun n:ℕ=>(1/Real.sqrt 5)/(n:ℝ)^exponent) atTop (𝓝 0) :=
  (tendsto_rpow_atTop exponent_range.1 |>.comp tendsto_natCast_atTop_atTop).const_div_atTop _

omit [DecidableEq α] in
private theorem normal_nonneg (a:α) (n:ℕ) : 0≤normalized a n:=by unfold normalized;positivity

theorem normalized_dyadic (a:α) (hr:Fintype.card α=2) :
    Tendsto (fun j:ℕ=>normalized a (2^j)) atTop (𝓝 constant) := by
  simpa only [normalized,Nat.cast_pow,Nat.cast_ofNat,power_scale] using dyadic_limit a hr

theorem global_limsup (a:α) (hr:Fintype.card α=2) :
    limsup (normalized a) atTop=constant := by
  have upper:∀ᶠ n:ℕ in atTop, normalized a n≤constant+(1/Real.sqrt 5)/(n:ℝ)^exponent := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pos:0<(n:ℝ)^exponent:=Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    unfold normalized;apply (div_le_iff₀ pos).mpr
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    exact global_envelope a hr n hn
  have h:Tendsto (fun n:ℕ=>constant+(1/Real.sqrt 5)/(n:ℝ)^exponent) atTop (𝓝 constant) :=
    by simpa using decay.const_add constant
  have ub: IsBoundedUnder (·≤·) atTop (normalized a):=h.isBoundedUnder_le.mono_le upper
  have cb : IsCoboundedUnder (·≤·) atTop (normalized a):=
    isCoboundedUnder_le_of_le _ (fun n=>normal_nonneg a n)
  have seq:=normalized_dyadic a hr
  refine le_antisymm ((limsup_le_limsup upper cb h.isBoundedUnder_le).trans_eq h.limsup_eq) ?_
  have tp:Tendsto (fun j:ℕ=>(2:ℕ)^j) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have seq' : limsup (normalized a ∘ (fun j:ℕ=>(2:ℕ)^j)) atTop=constant:=seq.limsup_eq
  rw [←seq']
  exact tp.limsup_comp_le_limsup (isCoboundedUnder_le_of_le _ (fun n=>normal_nonneg a n)) ub

theorem split_factor {θ:ℝ} (lo:0<θ) (hi:θ<1) : chordFactor θ<1 := by
  have pos:0<(1+θ)^exponent:=Real.rpow_pos_of_pos (by linarith) _
  rw [chordFactor,div_lt_one pos];exact chord_strict lo hi

/-- Each ray strictly inside a dyadic band has an upper limit smaller than
the power-of-two constant. No convergence on that individual ray is assumed. -/
theorem ray_limsup (a:α) (hr:Fintype.card α=2) (s k:ℕ) (θ:ℝ) (lo:0≤θ) (hi:θ≤1)
    (sz:(s:ℝ)=(1+θ)*2^k) :
    limsup (fun j:ℕ=>normalized a (s*2^j)) atTop ≤ constant*chordFactor θ := by
  have spos:0<(s:ℝ):=by rw [sz];positivity
  have hn:0<s:=by exact_mod_cast spos
  have tp:Tendsto (fun j:ℕ=>s*2^j) atTop atTop:=tendsto_atTop_mono
    (fun j=>Nat.le_mul_of_pos_left _ hn) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  have up (j:ℕ) : normalized a (s*2^j) ≤constant*chordFactor θ+(1/Real.sqrt 5)/((s*2^j:ℕ):ℝ)^exponent := by
    have npos:0<s*2^j:=by positivity
    have eq:((s*2^j:ℕ):ℝ)=(1+θ)*2^(k+j):=by push_cast;rw [sz,pow_add];ring
    have env:=phase_envelope a hr (s*2^j) (k+j) npos θ lo hi eq
    have rp:0<(1+θ)^exponent:=Real.rpow_pos_of_pos (by linarith) _
    have pos:0<((s*2^j:ℕ):ℝ)^exponent:=Real.rpow_pos_of_pos (by exact_mod_cast npos) _
    unfold normalized;apply (div_le_iff₀ pos).mpr
    rw [add_mul,div_mul_cancel₀ _ pos.ne',eq,Real.mul_rpow (by linarith) (by positivity),power_scale]
    unfold chordFactor
    convert env using 1;field_simp
  have decay':=decay.comp tp
  have h:Tendsto (fun j:ℕ=>constant*chordFactor θ+(1/Real.sqrt 5)/((s*2^j:ℕ):ℝ)^exponent) atTop
      (𝓝 (constant*chordFactor θ)):=by simpa only [Function.comp_apply,add_zero] using decay'.const_add (constant*chordFactor θ)
  exact (limsup_le_limsup (Eventually.of_forall up)
    (isCoboundedUnder_le_of_le _ (fun j=>normal_nonneg a (s*2^j))) h.isBoundedUnder_le).trans_eq h.limsup_eq

end FitchExtremum.Dyadic
