module

public import SweepTracts.MosaicDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {S : Type*} [Fintype S]

private def boundaryMap (q : S → S → ℝ) (C : S → Bool) (z : ℝ) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f x := if C x then lap q f x + z * f x else f x
  map_add' f g := by
    ext x
    simp only [Pi.add_apply]
    split
    · have he : lap q (f+g) x = lap q f x + lap q g x := by
        simp only [lap, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun y _ => by ring)
      rw [he]
      ring
    · rfl
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · have he : lap q (c • f) x = c * lap q f x := by
        simp only [lap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => by ring)
      rw [he]
      ring
    · rfl

private theorem zero_max
    (q : S → S → ℝ) (C : S → Bool) (z : ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (hz : 0 ≤ z) (he : escape q C)
    (f : S → ℝ) (hf : boundaryMap q C z f = 0) (a : S) : f a ≤ 0 := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f ⟨a, Finset.mem_univ a⟩
  have hm (y : S) := hx y (Finset.mem_univ y)
  have hzero (y : S) : (if C y then lap q f y + z*f y else f y) = 0 := congrFun hf y
  by_contra! ha
  have hp := lt_of_lt_of_le ha (hm a)
  obtain ⟨b, hb, hpath⟩ := he x
  have hpersist : ∀ {y}, Relation.ReflTransGen (fun u v => 0 < q u v) x y → f y = f x := by
    intro y h
    induction h with
    | refl => rfl
    | @tail u v _ hqv ih =>
      have hu : 0 < f u := ih.symm ▸ hp
      have hrow := hzero u
      split at hrow
      · have hnn (i : S) : 0 ≤ q u i * (f u - f i) :=
          mul_nonneg (hq u i) (sub_nonneg.mpr ((hm i).trans_eq ih.symm))
        have hq0 : q u v * (f u - f v) ≤ lap q f u :=
          Finset.single_le_sum (f := fun i => q u i * (f u - f i))
            (fun i _ => hnn i) (Finset.mem_univ v)
        have hlt : 0 < q u v := hqv
        have hnil : q u v * (f u - f v) = 0 := by
          linarith only [hrow, hnn v, hq0, mul_nonneg hz hu.le]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hnil).resolve_left hlt.ne')).symm.trans ih
      · exact (hu.ne' hrow).elim
  have hstop := hzero b
  simp [hb] at hstop
  exact hp.ne' ((hpersist hpath).symm.trans hstop)

/-- `prop:killed` Unique solution of the boundary system. -/
theorem killed_unique (q : S → S → ℝ) (C : S → Bool) (z : ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (hz : 0 ≤ z) (he : escape q C) (r : S → ℝ) :
    ∃! f, killed q C z r f := by
  have hi : Function.Injective (boundaryMap q C z) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    ext x
    have hn : boundaryMap q C z (-f) = 0 := by rw [map_neg, hf, neg_zero]
    exact le_antisymm (zero_max q C z hq hz he f hf x)
      (neg_nonpos.mp (zero_max q C z hq hz he (-f) hn x))
  obtain ⟨f, hf⟩ := LinearMap.surjective_of_injective hi r
  exact ⟨f, (fun x => congrFun hf x), fun g hg => hi ((show boundaryMap q C z g = r from
    funext hg).trans hf.symm)⟩

/-- `prop:killed` The first refresh recurrence for an absorbed chain. -/
theorem first_refresh (q : S → S → ℝ) (C : S → Bool) (z : ℝ) (r f : S → ℝ) :
    killed q C z r f ↔ ∀ x, if C x then
      ((∑ y, q x y) + z) * f x = r x + ∑ y, q x y * f y else f x = r x := by
  unfold killed
  apply forall_congr'
  intro x
  by_cases hx : C x = true
  · simp only [hx, ↓reduceIte, lap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    constructor <;> intro he <;> linarith
  · simp [hx]

end SweepTracts
