module
public import Phases
public import Rigidity

@[expose] public section
namespace FitchExtremum.Dyadic
open Profiles Real Filter
open scoped Topology goldenRatio

variable {α:Type*} [Fintype α] [DecidableEq α]

theorem strict_ray (a:α) (hr:Fintype.card α=2) (s k:ℕ) (θ:ℝ) (lo:0<θ) (hi:θ<1)
    (sz:(s:ℝ)=(1+θ)*2^k) :
    limsup (fun j:ℕ=>normalized a (s*2^j)) atTop < constant :=
  (ray_limsup a hr s k θ lo.le hi.le sz).trans_lt
    (by simpa using (mul_lt_mul_of_pos_left (split_factor lo hi) constant_pos))

theorem no_common_limit (a:α) (hr:Fintype.card α=2) :
    ¬∃ c:ℝ,Tendsto (normalized a) atTop (𝓝 c) := by
  rintro ⟨c,limit⟩
  have cc : c=constant:=limit.limsup_eq.symm.trans (global_limsup a hr)
  have grow:Tendsto (fun j:ℕ=>3*2^j) atTop atTop := tendsto_atTop_mono
    (fun j=>Nat.le_mul_of_pos_left _ (by decide : 0<3)) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  have ray:Tendsto (fun j:ℕ=>normalized a (3*2^j)) atTop (𝓝 c):=limit.comp grow
  have less:=strict_ray a hr 3 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  exact (ne_of_lt less) (ray.limsup_eq.trans cc)

theorem three_ray_witness (j:ℕ) :
    x (.fork (perfect j) (perfect (j+1)))=2*Nat.fib (j+2) := by
  rw [x_fork,(perfect_xy j).1,(perfect_xy j).2,(perfect_xy (j+1)).1,(perfect_xy (j+1)).2]
  change min (Nat.fib (j+2)+Nat.fib (j+2)) (Nat.fib (j+1)+Nat.fib (j+3))=_
  have step:Nat.fib (j+3)=Nat.fib (j+1)+Nat.fib (j+2):=Nat.fib_add_two
  have next:Nat.fib (j+2)=Nat.fib j+Nat.fib (j+1):=Nat.fib_add_two
  have inc:Nat.fib j≤Nat.fib (j+1):=Nat.fib_le_fib_succ
  omega

theorem three_ray_lower (a:α) (hr:Fintype.card α=2) (j:ℕ) :
    2*Nat.fib (j+2)≤extremum a (3*2^j) := by
  let t:=Shape.fork (perfect j) (perfect (j+1))
  have sz:leaves t=3*2^j:=by simp [t,leaves,pow_succ];ring
  obtain ⟨c,msg,ck⟩:=(sharp_extremum a (3*2^j) (by positivity)).1 t sz
  have b:=(minimum_le a t c msg).trans ck
  rwa [binary_cost a hr,three_ray_witness] at b

theorem three_ray_liminf (a:α) (hr:Fintype.card α=2) :
    2*constant/(3:ℝ)^exponent ≤ liminf (fun j:ℕ=>normalized a (3*2^j)) atTop := by
  let L:ℕ→ℝ:=fun j=>2*((Nat.fib (j+2):ℝ)/φ^j)/(3:ℝ)^exponent
  have limit:Tendsto L atTop (𝓝 (2*constant/(3:ℝ)^exponent)) :=
    ((fib_scaled 2).const_mul 2).div_const _
  have lower (j:ℕ):L j≤normalized a (3*2^j) := by
    unfold normalized L
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity),power_scale]
    have positive:0<(3:ℝ)^exponent:=Real.rpow_pos_of_pos (by norm_num) _
    have ph:0<φ^j:=pow_pos goldenRatio_pos _
    apply (le_div_iff₀ (mul_pos positive ph)).mpr
    calc 2 * ((Nat.fib (j+2):ℝ) / φ^j) / (3:ℝ)^exponent * ((3:ℝ)^exponent * φ^j)
          = 2*(Nat.fib (j+2):ℝ) := by field_simp
      _ ≤ (extremum a (3*2^j):ℝ) := by exact_mod_cast three_ray_lower a hr j
  have bnd:∀ j:ℕ,normalized a (3*2^j)≤constant+1/Real.sqrt 5 := by
    intro j
    let n:=3*2^j
    have hn:0<(n:ℕ):=by dsimp[n];positivity
    have power:1≤(n:ℝ)^exponent:=Real.one_le_rpow (by exact_mod_cast hn) exponent_range.1.le
    have pos:0<(n:ℝ)^exponent:=by linarith
    change (extremum a n:ℝ)/(n:ℝ)^exponent≤_
    apply (div_le_iff₀ pos).mpr
    have inv:0≤1/Real.sqrt 5:=by positivity
    have add:=mul_le_mul_of_nonneg_left power inv
    nlinarith only [global_envelope a hr n hn,add]
  rw [←limit.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall lower) limit.isBoundedUnder_ge (isCoboundedUnder_ge_of_le _ bnd)

theorem three_ray_bounds (a:α) (hr:Fintype.card α=2) :
    2*constant/(3:ℝ)^exponent ≤ liminf (fun j:ℕ=>normalized a (3*2^j)) atTop ∧
    limsup (fun j:ℕ=>normalized a (3*2^j)) atTop ≤ constant*(φ+φ^2)/(2*(3:ℝ)^exponent) ∧
    constant*(φ+φ^2)/(2*(3:ℝ)^exponent)<constant := by
  have scale : (3:ℝ)^exponent=(1+1/2:ℝ)^exponent*φ := by
    rw [←two_rpow,←Real.mul_rpow (by norm_num) (by norm_num)];norm_num
  have eq : constant*chordFactor (1/2) = constant*(φ+φ^2)/(2*(3:ℝ)^exponent) := by
    rw [scale,chordFactor]
    have valid:0<(1+1/2:ℝ)^exponent:=Real.rpow_pos_of_pos (by norm_num) _
    field_simp [goldenRatio_ne_zero];ring
  refine ⟨three_ray_liminf a hr,?_,?_⟩
  · rw [←eq];exact ray_limsup a hr 3 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  · rw [←eq];simpa using mul_lt_mul_of_pos_left (split_factor (θ:=1/2) (by norm_num) (by norm_num)) constant_pos

end FitchExtremum.Dyadic
