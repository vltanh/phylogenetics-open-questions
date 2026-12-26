module

public import QuintetIdeals.Models

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


private lemma x_nonzero (j : Fin 6) : emb (X j) ≠ 0 := emb_nonzero (X_ne_zero j)

lemma dvd0 (p : Observed) (hp : sub0 p = 0) : H0 ∣ p := by
  let x := emb f / emb c
  let δ := x^3 * emb b * (emb c + x^3 * (emb b)^2 * emb a)
  have hc : emb c ≠ 0 := x_nonzero _
  have hb : emb b ≠ 0 := x_nonzero _
  have hf : emb f ≠ 0 := x_nonzero _
  have hx : x ≠ 0 := div_ne_zero hf hc
  have hδ : δ ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) hb)
    have h : emb (c^4 + f^3*b^2*a) ≠ 0 := by
      apply emb_nonzero
      intro h
      have := congrArg (eval (fun _ : Fin 6 => (1 : ℂ))) h
      norm_num [a,b,c,f] at this
    simp only [map_add,map_mul,map_pow] at h
    unfold x
    field_simp
    exact div_ne_zero h (pow_ne_zero _ hc)
  let τ : Parameters →+* RationalFunctions :=
    eval₂Hom (emb.comp C) ![emb b,emb a,emb c,x,emb k / δ]
  apply clear_dvd emb (τ.comp sub0) emb_inj H0 2
    (by intro z; simp [τ,sub0,reducedMap]) _ primitive0 p (by rw [RingHom.comp_apply,hp,map_zero])
  intro n
  fin_cases n
  · apply cleared_eq
    simp [sub0,τ,reducedMap,py,a]
  · apply cleared_eq
    simp [sub0,τ,reducedMap,pb,b]
  · apply cleared_eq
    simp [sub0,τ,reducedMap,pt,c]
  · refine ⟨2,b*f^3,?_, -1, ?_⟩
    · change _ = emb c ^ 2 * _
      simp [τ,sub0,reducedMap,pb,pt,px,x]
      field_simp
    change c^2*d - b*f^3 = H0 * (-1)
    unfold H0
    ring
  · apply cleared_eq
    change _ = emb f
    simp [τ,sub0,reducedMap,pt,px,x]
    field_simp
  apply cleared_eq
  change _ = emb k
  simp [τ,sub0,reducedMap,pt,px,py,pb,pz]
  rw [mul_assoc, mul_assoc, ← mul_assoc (x^3)]
  exact div_mul_cancel₀ _ hδ

end QuintetIdeals
