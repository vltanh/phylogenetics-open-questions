module

public import CalibratedGap.Product

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

lemma ownOrbit (b : Row) : b ∈ orbit b :=
  mem_image.mpr ⟨Equiv.refl _, mem_univ _,rfl⟩

lemma inOrbit {b v : Row} (hv : v ∈ orbit b) :
    ∃ p : Equiv.Perm (Fin 3), v = b ∘ p := by
  obtain ⟨p,_,hp⟩ := mem_image.mp hv
  exact ⟨p,hp.symm⟩

lemma orbitPos (b : Row) : 0 < Fintype.card ↥(orbit b) :=
  Fintype.card_pos_iff.mpr ⟨⟨b,ownOrbit b⟩⟩

lemma normalized (b : Row) (f : ℕ → ℝ) (hf : ConditionalBankLaw b f) (i : Fin 3) :
    (∑ v : ↥(orbit b), f (v.val i)) = 1 := by
  rw [← hf.2.2 i]
  exact sum_coe_sort (orbit b) (fun v => f (v i))

lemma fNonneg (b : Row) (f : ℕ → ℝ) (hf : ConditionalBankLaw b f)
    (v : ↥(orbit b)) (j : Fin 3) : 0 ≤ f (v.val j) := by
  obtain ⟨p,hp⟩ := inOrbit v.property
  rw [hp]
  exact hf.2.1 _

/-- `lem:orbit` A symmetric mixture of the true-label laws is uniform on the orbit. -/
theorem uniformOrbit (b : Row) (f : ℕ → ℝ)
    (hf : ConditionalBankLaw b f) (v : ↥(orbit b)) :
    (∑ i, f (v.val i)) / 3 = uniform ↥(orbit b) v := by
  have e (w : ↥(orbit b)) : (∑ i, f (w.val i)) = ∑ i, f (b i) := by
    obtain ⟨p,hp⟩ := inOrbit w.property
    rw [hp]
    exact Equiv.sum_comp p (fun i => f (b i))
  have h : (Fintype.card ↥(orbit b) : ℝ) * (∑ i, f (b i)) = 3 := by
    calc
      _ = ∑ w : ↥(orbit b), ∑ i, f (w.val i) := by simp [e]
      _ = _ := by rw [sum_comm]; simp only [normalized b f hf, Fin.sum_univ_three]; norm_num
  rw [e, uniform]
  have hn : (Fintype.card ↥(orbit b) : ℝ) ≠ 0 := by exact_mod_cast (orbitPos _).ne'
  field_simp
  linear_combination h

/-- `lem:orbit` The conditional null mixture is a probability law at every internal length. -/
theorem tiltLaw (b : Row) (x : ℝ) (f : ℕ → ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ConditionalBankLaw b f) : Law (rowTilt b x f) := by
  constructor
  · intro v
    exact add_nonneg (mul_nonneg (div_nonneg hx.1 (by norm_num))
      (sum_nonneg fun i _ => fNonneg _ _ hf v i))
      (mul_nonneg (sub_nonneg.mpr hx.2) (fNonneg _ _ hf v _))
  · simp only [rowTilt, nullRowMass,sum_add_distrib,← mul_sum,normalized b f hf]
    rw [sum_comm]
    simp only [normalized b f hf, Fin.sum_univ_three]
    ring

lemma swapMem (b : Row) (v : ↥(orbit b)) (j : Fin 3) :
    v.val ∘ Equiv.swap 0 j ∈ orbit b := by
  obtain ⟨p,hp⟩ := inOrbit v.property
  rw [hp]
  exact mem_image.mpr ⟨(Equiv.swap 0 j).trans p,mem_univ _,rfl⟩

lemma swapToward (b : Row) (v : ↥(orbit b)) (j : Fin 3)
    (h : v.val 0 ≤ v.val j) : towardNull v.val (v.val ∘ Equiv.swap 0 j) := by
  refine ⟨Equiv.sum_comp (Equiv.swap 0 j) v.val,?_⟩
  constructor <;> fin_cases j <;> simp_all [Equiv.swap_apply_def]

lemma coordinateExchange (b : Row) (f : ℕ → ℝ) (hf : ConditionalBankLaw b f)
    (A : ↥(orbit b) → ℝ)
    (ha : ∀ v w, towardNull v.val w.val → A w ≤ A v)
    (j : Fin 3) :
    (∑ v : ↥(orbit b), f (v.val 0)*A v) ≤ ∑ v : ↥(orbit b), f (v.val j)*A v := by
  let S : Equiv.Perm ↥(orbit b) := {
    toFun := fun v => ⟨_,swapMem b v j⟩
    invFun := fun v => ⟨_,swapMem b v j⟩
    left_inv := by intro v; ext i; simp
    right_inv := by intro v; ext i; simp }
  have ss (v : ↥(orbit b)) : S (S v) = v := by ext i; simp [S]
  have e0 (v : ↥(orbit b)) : (S v).val 0 = v.val j := by simp [S]
  have ej (v : ↥(orbit b)) : (S v).val j = v.val 0 := by simp [S]
  have same (v) (h : v.val 0 ≤ v.val j) : A (S v) ≤ A v :=
    ha v (S v) (swapToward b v j h)
  let H (v : ↥(orbit b)) := (f (v.val j) - f (v.val 0))*A v
  have ep (v) : 0 ≤ H v + H (S v) := by
    have ep' : H v + H (S v) = (f (v.val j) - f (v.val 0))*(A v-A (S v)) := by
      simp only [H, e0, ej]
      ring
    rw [ep']
    rcases le_total (v.val 0) (v.val j) with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hf.1 h)) (sub_nonneg.mpr (same _ h))
    · have e : A v ≤ A (S v) := by
        have he := same (S v) (by rw [e0,ej]; exact h)
        rw [ss] at he
        exact he
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.1 h)) (sub_nonpos.mpr e)
  have he := sum_nonneg (s := univ) (fun v _ => ep v)
  rw [sum_add_distrib, Equiv.sum_comp S H] at he
  simp only [H,sub_mul,sum_sub_distrib] at he
  linarith

/-- `lem:exchange` Swapping a larger count into the null position reduces the conditional evidence. -/
theorem oneTilt (b : Row) (x : ℝ) (f : ℕ → ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ConditionalBankLaw b f) (A : ↥(orbit b) → ℝ)
    (ha : ∀ v w, towardNull v.val w.val → A w ≤ A v) :
    (∑ v, rowTilt b x f v * A v) ≤ ∑ v, uniform ↥(orbit b) v * A v := by
  have lower : (∑ v, f (v.val 0)*A v) ≤ ∑ v, uniform ↥(orbit b) v * A v := by
    simp only [← uniformOrbit _ _ hf, Fin.sum_univ_three, div_mul_eq_mul_div, add_mul]
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    have e1 := coordinateExchange b f hf A ha 1
    have e2 := coordinateExchange b f hf A ha 2
    linarith
  have mix (v : ↥(orbit b)) : rowTilt b x f v =
      x * uniform ↥(orbit b) v + (1-x)*f (v.val 0) := by
    rw [← uniformOrbit _ _ hf]
    unfold rowTilt nullRowMass
    ring
  simp only [mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hx.2)]

end CalibratedGap
