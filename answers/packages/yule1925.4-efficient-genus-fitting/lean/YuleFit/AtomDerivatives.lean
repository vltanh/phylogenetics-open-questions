module
public import YuleFit.TailNormalization
@[expose] public noncomputable section
namespace YuleFit

def tailAtom (a θ : ℝ) (k : ℕ) := a^(θ+1)*(1-a)^k

def atomDirection (a θ x y : ℝ) (k : ℕ) :=
  x*((θ+1)/a-(k:ℝ)/(1-a))+y*Real.log a

lemma ratio_gradient (a : ℝ) (ha : 0<a) : HasDerivAt tailRatio (-1/a^2) a := by
  have d := ((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)).div (hasDerivAt_id a) ha.ne'
  change HasDerivAt (fun z : ℝ => (1-z)/z) _ a
  convert d using 1
  · simp only [Pi.sub_def,Pi.div_def,id_eq]
  · simp only [id_eq,zero_sub,mul_one,Pi.sub_apply]
    ring

lemma h_cutoff_gradient (a θ : ℝ) (ha : 0<a) :
    HasDerivAt (fun z => H z θ) (-θ/a^2) a := by
  have result := (ratio_gradient a ha).const_mul θ
  convert result using 1
  · funext z
    unfold H tailRatio
    ring
  · ring

lemma h_shape_gradient (a θ : ℝ) : HasDerivAt (H a) (tailRatio a) θ := by
  have d := (hasDerivAt_id θ).mul_const (tailRatio a)
  convert d using 1
  · funext z
    unfold H tailRatio
    simp only [id_eq]
    ring
  · simp

lemma atom_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun z => tailAtom z θ k)
      (tailAtom a θ k*((θ+1)/a-(k:ℝ)/(1-a))) a := by
  have raw := ((hasDerivAt_id a).rpow_const (p := θ+1) (Or.inl ha.ne')).mul
    (((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)).pow k)
  change HasDerivAt (fun z => z^(θ+1)*(1-z)^k) _ a
  convert raw using 1
  · simp only [Pi.mul_def,Pi.sub_def,Pi.pow_def,id_eq]
  · simp only [one_mul,zero_sub,id_eq,Pi.pow_apply,Pi.sub_apply,add_sub_cancel_right]
    unfold tailAtom
    rw [Real.rpow_add ha,Real.rpow_one]
    cases k with
    | zero =>
      simp only [pow_zero,Nat.cast_zero,zero_mul,mul_zero,zero_div,sub_zero]
      field_simp <;> ring
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      field_simp <;> ring

lemma atom_shape_gradient (a θ : ℝ) (ha : 0<a) (k : ℕ) :
    HasDerivAt (fun z => tailAtom a z k) (tailAtom a θ k*Real.log a) θ := by
  have raw := (((hasDerivAt_id θ).add_const 1).const_rpow ha).mul_const ((1-a)^k)
  change HasDerivAt (fun z => a^(z+1)*(1-a)^k) _ θ
  convert raw using 1
  · simp only [id_eq]
  · simp only [id_eq,add_zero,mul_one]
    unfold tailAtom
    ring

end YuleFit
