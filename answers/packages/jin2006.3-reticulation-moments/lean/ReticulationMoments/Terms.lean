module

public import ReticulationMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

abbrev Mask (m : Model R I X) (i : I) := ↥(m.scope i) → Bool

def flip (m : Model R I X) (i : I) : Mask m i ≃ Switching m i where
  toFun s := fun r h => s ⟨r,h⟩
  invFun s := fun r => s r.val r.property
  left_inv _ := rfl
  right_inv _ := rfl

def oneBit (u : Bool) (t : ℝ) := if u then t else (1 : ℝ)

def basis (m : Model R I X) (i : I) (u : Mask m i) (g : Point R) :=
  ∏ r : ↥(m.scope i), oneBit (u r) (g r : ℝ)

def coef (s u : Bool) : ℝ :=
  match s, u with
  | true, true => 1
  | true, false => 0
  | false, true => -1
  | false, false => 1

def ask (u s : Bool) : ℝ := if u && !s then 0 else 1

def chance (m : Model R I X) (i : I) (s : Mask m i) (g : Point R) :=
  ∏ r : ↥(m.scope i), bernoulli (g r : ℝ) (s r)

variable [DecidableEq R]

lemma chance_expand (m : Model R I X) (i : I) (s : Mask m i) (g : Point R) :
    chance m i s g = ∑ u : Mask m i,
      (∏ r, coef (s r) (u r)) * basis m i u g := by
  classical
  have h (r : ↥(m.scope i)) : bernoulli (g r : ℝ) (s r) =
      ∑ v, coef (s r) v * oneBit v (g r : ℝ) := by
    rw [Fintype.sum_bool]
    cases s r <;> simp [bernoulli,coef,oneBit]
    ring
  simp_rw [chance,h]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib,basis]

lemma basis_expand (m : Model R I X) (i : I) (u : Mask m i) (g : Point R) :
    basis m i u g = ∑ s : Mask m i, (∏ r, ask (u r) (s r)) * chance m i s g := by
  classical
  have h (r : ↥(m.scope i)) : oneBit (u r) (g r : ℝ) =
      ∑ v, ask (u r) v * bernoulli (g r : ℝ) v := by
    rw [Fintype.sum_bool]
    cases u r <;> simp [bernoulli,ask,oneBit]
  simp_rw [basis,h]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib,chance]

variable [Fintype R]

lemma emit (m : Model R I X) (i : I) (x : X i) (g : Point R) :
    siteFactor m i x g = ∑ s : Mask m i,
      m.emission i x (flip m i s) * chance m i s g := by
  classical
  unfold siteFactor
  exact (Fintype.sum_equiv (flip m i) _ _ (fun _ => rfl)).symm

lemma site_expansion (m : Model R I X) (i : I) (x : X i) :
    ∃ w : Mask m i → ℝ, ∀ g, siteFactor m i x g = ∑ u, w u * basis m i u g := by
  refine ⟨fun u => ∑ s : Mask m i, m.emission i x (flip m i s) * ∏ r, coef (s r) (u r),?_⟩
  intro g
  rw [emit]
  simp_rw [chance_expand,mul_sum]
  rw [sum_comm]
  simp_rw [sum_mul,mul_assoc]

lemma decode_site [∀ i, Fintype (X i)] (m : Model R I X) (h : hasLeftInverse m)
    (i : I) (u : Mask m i) :
    ∃ w : X i → ℝ, ∀ g, basis m i u g = ∑ x, w x * siteFactor m i x g := by
  classical
  obtain ⟨l,hl⟩ := h i
  let a (s : Mask m i) := ∏ r, ask (u r) (s r)
  refine ⟨fun x => ∑ s, a s * l (flip m i s) x,?_⟩
  intro g
  have one (s : Mask m i) :
      (∑ x, l (flip m i s) x * siteFactor m i x g) = chance m i s g := by
    simp_rw [emit,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,hl,Equiv.apply_eq_iff_eq]
    simp
  rw [basis_expand]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset (X i)))]
  simp_rw [← mul_sum,one]
  rfl

end

end ReticulationMoments.Proof
