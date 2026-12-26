module

public import QuintetIdeals.Models

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


lemma dvd4 (p : Observed) (hp : sub4 p = 0) : H4 ∣ p := by
  let x := emb f / emb c
  let z := (5*emb d + 2*emb a * x^6 * emb b^3) / (3*emb c*x^3*emb b)
  have hc : emb c ≠ 0 := emb_nonzero (X_ne_zero _)
  have hb : emb b ≠ 0 := emb_nonzero (X_ne_zero _)
  have hf : emb f ≠ 0 := emb_nonzero (X_ne_zero _)
  have hx : x ≠ 0 := div_ne_zero hf hc
  let τ : Parameters →+* RationalFunctions :=
    eval₂Hom (emb.comp C) ![emb b,emb a,emb c,x,z]
  have hr (z : ℂ) : τ (C z) = (emb.comp C) z := by simp [τ]
  have hv : τ value4 = emb d := by
    simp only [value4,map_mul,map_sub,map_pow,hr,map_div₀,map_ofNat,map_one]
    simp [τ,pt,pz,px,pb,py,z]
    field_simp
    ring
  apply clear_dvd emb (τ.comp sub4) emb_inj H4 2
    (by intro w; simp [τ,sub4,reducedMap]) _ primitive4 p (by rw [RingHom.comp_apply,hp,map_zero])
  intro n
  fin_cases n
  · apply cleared_eq
    simp [sub4,τ,reducedMap,py,a]
  · apply cleared_eq
    simp [sub4,τ,reducedMap,pb,b]
  · apply cleared_eq
    simp [sub4,τ,reducedMap,pt,c]
  · apply cleared_eq
    change _ = emb d
    simp [sub4,reducedMap,hv]
  · apply cleared_eq
    change _ = emb f
    simp [τ,sub4,reducedMap,pt,px,x]
    field_simp
  let w := C ((3:ℂ)⁻¹) * (3*b*f^3*c^4 + a*b^3*f^6 - 2*d*c^6)
  refine ⟨6,w,?_, C ((3:ℂ)⁻¹), ?_⟩
  · change _ = emb c ^ 6 * _
    have he : emb (C ((3:ℂ)⁻¹)) = (3:RationalFunctions)⁻¹ := by
      change (emb.comp C) _ = _
      rw [map_inv₀,map_ofNat]
    simp only [RingHom.comp_apply,sub4,reducedMap,eval₂Hom_X',Matrix.cons_val,Fin.reduceFinMk,
      w,map_mul,map_sub,map_pow,map_add,he,hv,hr,map_div₀,map_ofNat,map_one]
    simp [τ,pb,pt,px,py,x]
    field_simp
    ring
  have h1 : 3*C ((3 : ℂ)⁻¹) = (1 : Observed) := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C : ℂ →+* Observed) (show (3:ℂ)*3⁻¹=1 by norm_num)
  change c^6*k - w = H4 * _
  unfold w H4
  linear_combination -(k*c^6) * h1

end QuintetIdeals
