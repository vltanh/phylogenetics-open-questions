module
public import YuleFit.TailIntegrals
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology

def tailPower (c θ z : ℝ) := (1+c*z)^θ
def tailPowerFirst (c θ z : ℝ) := θ*c*tailPower c (θ-1) z

def tailDirection (c θ dc y z : ℝ) :=
  (θ*dc+c*y)*tailPower c θ z + (θ*c)*θ*dc*z*tailPower c (θ-1) z +
    (θ*c)*y*tailPower c θ z*Real.log (1+c*z)

def tailDirectionFirst (c θ dc y z : ℝ) :=
  (θ*dc+c*y)*tailPowerFirst c θ z +
    (θ*c)*θ*dc*(tailPower c (θ-1) z+z*tailPowerFirst c (θ-1) z) +
    (θ*c)*y*(tailPowerFirst c θ z*Real.log (1+c*z)+tailPower c θ z*c/(1+c*z))

lemma tail_power_gradient (c θ z : ℝ) (h : 0<1+c*z) :
    HasDerivAt (tailPower c θ) (tailPowerFirst c θ z) z := by
  change HasDerivAt (fun t : ℝ => (1+c*t)^θ) (θ*c*(1+c*z)^(θ-1)) z
  have base := (hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id z).const_mul c)
  have deriv := base.rpow_const (p := θ) (Or.inl h.ne')
  simpa only [tailPower,tailPowerFirst,Pi.add_def,Pi.mul_def,id_eq,mul_one,zero_add,mul_comm] using deriv

lemma tail_direction_gradient (c θ dc y z : ℝ) (h : 0<1+c*z) :
    HasDerivAt (tailDirection c θ dc y) (tailDirectionFirst c θ dc y z) z := by
  have p := tail_power_gradient c θ z h
  have q := tail_power_gradient c (θ-1) z h
  have base := (hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id z).const_mul c)
  have log := base.log h.ne'
  have d := ((p.const_mul (θ*dc+c*y)).add
    ((((hasDerivAt_id z).const_mul ((θ*c)*θ*dc))).mul q)).add
    ((p.const_mul ((θ*c)*y)).mul log)
  change HasDerivAt (fun t => tailDirection c θ dc y t) _ z
  convert d using 1
  · simp only [tailDirection,Pi.mul_def,Pi.add_def,id_eq]
  · dsimp [tailDirectionFirst]
    simp only [mul_one,zero_add]
    ring

lemma tail_direction_contDiff (c θ dc y z : ℝ) (h : 0<1+c*z) :
    ContDiffAt ℝ 3 (tailDirection c θ dc y) z := by
  have base : ContDiffAt ℝ 3 (fun t : ℝ => 1+c*t) z := by fun_prop
  have p : ContDiffAt ℝ 3 (tailPower c θ) z := base.rpow_const_of_ne h.ne'
  have q : ContDiffAt ℝ 3 (tailPower c (θ-1)) z := base.rpow_const_of_ne h.ne'
  have l := base.log h.ne'
  have result : ContDiffAt ℝ 3 (fun t : ℝ =>
      (θ*dc+c*y)*tailPower c θ t+((θ*c)*θ*dc)*t*tailPower c (θ-1) t+
        ((θ*c)*y)*tailPower c θ t*Real.log (1+c*t)) z :=
    ((contDiffAt_const.mul p).add ((contDiffAt_const.mul contDiffAt_id).mul q)).add
      ((contDiffAt_const.mul p).mul l)
  change ContDiffAt ℝ 3 (fun t => tailDirection c θ dc y t) z
  simpa only [tailDirection,Pi.add_def,Pi.mul_def,id_eq] using result

lemma tail_direction_zero (c θ dc y : ℝ) : tailDirection c θ dc y 0=θ*dc+c*y := by
  simp [tailDirection,tailPower]

lemma tail_direction_first_zero (c θ dc y : ℝ) :
    deriv (tailDirection c θ dc y) 0=2*(θ*c)*(θ*dc+c*y) := by
  rw [(tail_direction_gradient c θ dc y 0 (by norm_num)).deriv]
  simp only [tailDirectionFirst,tailPowerFirst,tailPower,mul_zero,add_zero,Real.one_rpow,Real.log_one,
    mul_one,zero_mul,div_one]
  ring


lemma tail_direction_second_zero (c θ dc y : ℝ) :
    deriv (deriv (tailDirection c θ dc y)) 0 =
      (θ*dc+c*y)*θ*(θ-1)*c^2 + (θ*c)*θ*dc*(2*(θ-1)*c) +
        (θ*c)*y*c^2*(2*θ-1) := by
  have powers (t : ℝ) : HasDerivAt (tailPower c t) (t*c) 0 :=
    (tail_power_gradient c t 0 (by norm_num)).congr_deriv (by simp [tailPowerFirst,tailPower])
  have firsts (t : ℝ) : HasDerivAt (tailPowerFirst c t) (t*(t-1)*c^2) 0 := by
    change HasDerivAt (fun z => t*c*tailPower c (t-1) z) _ 0
    convert (powers (t-1)).const_mul (t*c) using 1
    ring
  have base : HasDerivAt (fun z : ℝ => 1+c*z) c 0 := by
    simpa only [Pi.add_def,Pi.mul_def,id_eq,mul_one,zero_add] using
      (hasDerivAt_const 0 (1:ℝ)).add ((hasDerivAt_id 0).const_mul c)
  have logs : HasDerivAt (fun z : ℝ => Real.log (1+c*z)) c 0 := by
    simpa only [mul_zero,add_zero,div_one] using base.log (by norm_num : (1+c*(0:ℝ))≠0)
  have quotient : HasDerivAt (fun z : ℝ => tailPower c θ z*c/(1+c*z)) ((θ-1)*c^2) 0 := by
    convert ((powers θ).mul_const c).div base (by norm_num : (1+c*(0:ℝ))≠0) using 1
    simp only [tailPower,mul_zero,add_zero,Real.one_rpow,mul_one,one_mul,pow_one,one_pow,div_one]
    ring
  have whole := (((firsts θ).const_mul (θ*dc+c*y)).add
    (((powers (θ-1)).add ((hasDerivAt_id 0).mul (firsts (θ-1)))).const_mul ((θ*c)*θ*dc))).add
      ((((firsts θ).mul logs).add quotient).const_mul ((θ*c)*y))
  have derivative : HasDerivAt (tailDirectionFirst c θ dc y)
      ((θ*dc+c*y)*θ*(θ-1)*c^2+(θ*c)*θ*dc*(2*(θ-1)*c)+(θ*c)*y*c^2*(2*θ-1)) 0 := by
    change HasDerivAt (fun z => tailDirectionFirst c θ dc y z) _ 0
    convert whole using 1
    · simp only [tailDirectionFirst,Pi.add_def,Pi.mul_def,Pi.div_def,id_eq]
    · simp only [tailPowerFirst,tailPower,mul_zero,add_zero,Real.one_rpow,Real.log_one,mul_one,one_mul,zero_mul,id_eq]
      ring
  have cont : Continuous (fun z : ℝ => 1+c*z) := by fun_prop
  have ev : ∀ᶠ z : ℝ in nhds 0,0<1+c*z :=
    (isOpen_lt continuous_const cont).mem_nhds (by norm_num)
  have eq : deriv (tailDirection c θ dc y) =ᶠ[nhds 0] tailDirectionFirst c θ dc y := by
    filter_upwards [ev] with z hz
    exact (tail_direction_gradient c θ dc y z hz).deriv
  rw [eq.deriv_eq]
  exact derivative.deriv

end YuleFit
