module

public import QuintetIdeals.Models

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


lemma dvd5 (p : Observed) (hp : sub5 p = 0) : H5 ∣ p := by
  let E := AlgebraicClosure RationalFunctions
  let i : Observed →+* E := (algebraMap RationalFunctions E).comp emb
  have hi : Function.Injective i := (algebraMap RationalFunctions E).injective.comp emb_inj
  have hi' (j : Fin 6) : i (X j) ≠ 0 := fun h => X_ne_zero _ (hi (h.trans (map_zero i).symm))
  have hk : i k ≠ 0 := hi' _
  have hb : i b ≠ 0 := hi' _
  have hf : i f ≠ 0 := hi' _
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (i k / (i b * i f)) (by decide : 0 < (2 : ℕ))
  let y := i d * (i f)^3 / (i k)^3
  let τ : Parameters →+* E :=
    eval₂Hom (i.comp C) ![i b,y,i c,x,i f]
  apply clear_dvd i (τ.comp sub5) hi H5 5
    (by intro z; simp [τ,sub5,reducedMap]) _ primitive5 p (by rw [RingHom.comp_apply,hp,map_zero])
  intro n
  fin_cases n
  · refine ⟨3,d*f^3,?_, 1, ?_⟩
    · change _ = i k ^ 3 * _
      simp [τ,sub5,reducedMap,py,y]
      field_simp
    change k^3*a - d*f^3 = H5 * 1
    unfold H5
    ring
  · apply cleared_eq
    simp [sub5,τ,reducedMap,pb,b]
  · apply cleared_eq
    simp [sub5,τ,reducedMap,pt,c]
  · apply cleared_eq
    change _ = i d
    simp [sub5,τ,reducedMap,py,px,pb,y]
    rw [show x ^ 6 = (x^2)^3 by ring,hx]
    field_simp
  · apply cleared_eq
    simp [sub5,τ,reducedMap,pz,f]
  apply cleared_eq
  change _ = i k
  simp [sub5,τ,reducedMap,pb,px,pz,hx]
  field_simp

end QuintetIdeals
