module

public import QuintetIdeals.Charts

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial

def sub0 : Observed →+* Parameters := reducedMap
  ![py,pb,pt,pb*pt*px^3,pt*px,pz*px^3*pb*(pt+px^3*pb^2*py)]

def value4 : Parameters :=
  C ((1 : ℂ) / 5) * (3*pt*pz*px^3*pb-2*py*px^6*pb^3)

def sub4 : Observed →+* Parameters := reducedMap
  ![py,pb,pt,value4,pt*px,pb*pt*px^3-C ((2 : ℂ)/3)*value4+C ((1 : ℂ)/3)*py*pb^3*px^6]

def sub5 : Observed →+* Parameters := reducedMap
  ![py,pb,pt,py*px^6*pb^3,pz,pb*px^2*pz]

lemma factor_map0 : model0 = sub0.comp chart04 := by
  apply ringHom_ext
  · intro z
    simp [sub0,chart04,model0,reducedMap]
  intro i
  fin_cases i <;> simp [sub0,chart04,model0,reducedMap,a,b,c,d,f,k]

lemma factor_map4 : model4 = sub4.comp chart04 := by
  apply ringHom_ext
  · intro z
    simp [sub4,chart04,model4,reducedMap]
  intro i
  fin_cases i <;> simp [sub4,chart04,model4,value4,reducedMap,a,b,c,d,f,k]

lemma factor_map5 : model5 = sub5.comp chart5 := by
  apply ringHom_ext
  · intro z
    simp [sub5,chart5,model5,reducedMap]
  intro i
  fin_cases i <;> simp [sub5,chart5,model5,reducedMap,a,b,c,d,f,k]

lemma vanish0 : sub0 H0 = 0 := by
  simp [sub0,H0,b,c,d,f,reducedMap]
  ring

lemma vanish4 : sub4 H4 = 0 := by
  have h2 : 3*C ((2 : ℂ)/3) = (2 : Parameters) := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C : ℂ →+* Parameters) (show (3:ℂ)*(2/3)=2 by norm_num)
  have h1 : 3*C ((3 : ℂ)⁻¹) = (1 : Parameters) := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C : ℂ →+* Parameters) (show (3:ℂ)*3⁻¹=1 by norm_num)
  simp [sub4,H4,a,b,c,d,f,k,reducedMap]
  linear_combination -(value4 * pt^6) * h2 + (py*pb^3*px^6*pt^6) * h1

lemma vanish5 : sub5 H5 = 0 := by
  simp [sub5,H5,a,d,f,k,reducedMap]
  ring

lemma model0_s : model0 s ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ : Fin 5 => (0 : ℂ))) h
  simp [model0,s,b,reducedMap,pb] at this

lemma model4_s : model4 s ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ : Fin 5 => (0 : ℂ))) h
  simp [model4,s,b,reducedMap,pb] at this

lemma model5_s : model5 s ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ : Fin 5 => (0 : ℂ))) h
  simp [model5,s,b,reducedMap,pb] at this

lemma primitive0 : ¬ c ∣ H0 := by
  rintro ⟨q,hq⟩
  have := congrArg (eval (![1,1,0,1,1,1] : Fin 6 → ℂ)) hq
  norm_num [H0,b,c,d,f] at this

lemma primitive4 : ¬ c ∣ H4 := by
  rintro ⟨q,hq⟩
  have := congrArg (eval (![1,1,0,1,1,1] : Fin 6 → ℂ)) hq
  norm_num [H4,a,b,c,d,f,k] at this

lemma primitive5 : ¬ k ∣ H5 := by
  rintro ⟨q,hq⟩
  have := congrArg (eval (![1,1,1,1,1,0] : Fin 6 → ℂ)) hq
  norm_num [H5,a,d,f,k] at this

end QuintetIdeals
