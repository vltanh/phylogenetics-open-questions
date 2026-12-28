module

public import ThinBinets.SampleData

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem line_unique {i j : F} (h : i ≠ j) :
    Bijective fun u : F × F => (line u i, line u j) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp [line] at e
    have z : (a-c)*(i-j) = 0 := by
      linear_combination e.1 - e.2
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr h))
    subst c
    simp_all
  · rintro ⟨x,y⟩
    refine ⟨((x-y)/(i-j),x-((x-y)/(i-j))*i),?_⟩
    simp only [line, Prod.mk.injEq]
    constructor
    · ring
    · field_simp [sub_ne_zero.mpr h]
      ring

theorem field_pos (F : Type) [Fintype F] [Nonempty F] : 0 < FieldSize F := by
  unfold FieldSize
  exact_mod_cast Fintype.card_pos

theorem bias_zero (g : F → ℝ) : ∑ x, bias g x = 0 := by
  have h := field_pos F
  rw [show (∑ x, bias g x) = (∑ x, g x) - FieldSize F * ((∑ y, g y) / FieldSize F)
    from by simp [bias,sum_sub_distrib,nsmul_eq_mul,FieldSize]]
  field_simp
  ring

/-- `lem:orth` Centred functions at different arguments of a random affine map are orthogonal. -/
theorem orthogonal {i j : F} (h : i ≠ j) (f g : F → ℝ) (hf : ∑ x, f x = 0) :
    (∑ u : F × F, f (line u i) * g (line u j)) = 0 := by
  rw [Fintype.sum_bijective _ (line_unique h) _
    (fun z : F × F => f z.1 * g z.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul,hf,zero_mul]

/-- `lem:variance` A sum along an affine sample has mean square at most the sum of the individual bounds. -/
theorem variance_bound (I : Finset F) (f : F → F → ℝ) (b : ℝ)
    (h : ∀ i, ∑ x, f i x = 0) (hb : ∀ i x, |f i x| ≤ b) :
    (∑ u : F × F, (∑ i ∈ I, f i (line u i))^2) ≤
      FieldSize (F × F) * I.card * b^2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  have aux (i : F) (hi : i ∈ I) :
      ∑ u : F × F, ∑ j ∈ I, f j (line u j) * f i (line u i) ≤
      FieldSize (F × F) * (b * b) := by
    rw [sum_comm, sum_eq_single_of_mem i hi (fun j _ ne =>
      orthogonal ne _ _ (h j))]
    calc
      _ ≤ ∑ _ : F × F, b*b := sum_le_sum fun u _ => by
        simpa [sq] using sq_le_sq.mpr ((hb i (line u i)).trans (le_abs_self _))
      _ = _ := by simp [nsmul_eq_mul,FieldSize]
  refine (sum_le_sum aux).trans_eq ?_
  simp [nsmul_eq_mul]
  ring

/-- `lem:mae` The mean absolute error of affine sampling is small for a sufficiently large sample. -/
theorem absolute_bound (I : Finset F) (f : F → F → ℝ) (b δ : ℝ) (pd : 0 < δ)
    (h : ∀ i, ∑ x, f i x = 0) (hb : ∀ i x, |f i x| ≤ b)
    (big : b^2 ≤ I.card * δ^2) :
    (∑ u : F × F, |∑ i ∈ I, f i (line u i)|) ≤
      FieldSize (F × F) * (I.card * δ) := by
  let z (u : F × F) := ∑ i ∈ I, f i (line u i)
  have h₁ : (∑ u, |z u|)^2 ≤ FieldSize (F × F) * ∑ u, (z u)^2 := by
    simpa [FieldSize,nsmul_eq_mul] using
      (sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun u => |z u|))
  have c := field_pos (F × F)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (variance_bound I f b h hb) c.le)
  have h₃ := mul_le_mul_of_nonneg_left big (show 0 ≤ FieldSize (F × F) * I.card by positivity)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ c.le)
  have goal : (∑ u, |z u|)^2 ≤ (FieldSize (F × F) * (I.card * δ))^2 :=
    h₄.trans_eq (by ring)
  exact le_of_sq_le_sq goal (by positivity)

theorem bias_bound {g : F → ℝ} (h : ∀ x, 0 ≤ g x ∧ g x ≤ 2) (x : F) :
    |bias g x| ≤ 2 := by
  have p := field_pos F
  have hn : 0 ≤ (∑ y, g y) / FieldSize F :=
    div_nonneg (sum_nonneg fun y _ => (h y).1) p.le
  have hl : (∑ y, g y) / FieldSize F ≤ 2 := by
    apply (div_le_iff₀ p).mpr
    refine (sum_le_sum (s:=univ) (fun y _ => (h y).2)).trans_eq ?_
    simp [FieldSize,nsmul_eq_mul,mul_comm]
  exact abs_sub_le_iff.mpr ⟨by linarith [(h x).2],by linarith [(h x).1]⟩

theorem estimate_error {I : Finset F} {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {g : F → ℝ} (h : ∀ x, 0 ≤ g x ∧ g x ≤ 2) :
    (∑ u, deviation I u g) ≤ FieldSize (F × F) * (FieldSize F * δ) := by
  have hI : (0:ℝ) < I.card := by
    by_contra! n
    have e := le_antisymm n (by positivity)
    norm_num [e] at big
  have p := field_pos F
  have eq (u) : deviation I u g =
      FieldSize F / I.card * |∑ i ∈ I, bias g (line u i)| := by
    unfold deviation estimate
    rw [← abs_of_nonneg (show 0 ≤ FieldSize F / I.card by positivity),← abs_mul]
    congr 1
    rw [abs_of_nonneg (show 0 ≤ FieldSize F / I.card by positivity)]
    simp only [bias,sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
  simp_rw [eq]
  rw [← mul_sum]
  have hb := absolute_bound I (fun _ => bias g) 2 δ pd (fun _ => bias_zero g)
    (fun _ => bias_bound h) (by norm_num; exact big)
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ FieldSize F / I.card by positivity)).trans_eq ?_
  field_simp

/-- `lem:sample` One affine sample simultaneously controls the aggregate error of a family of functions. -/
theorem joint_sample {A : Type} [Fintype A] {I : Finset F} {δ : ℝ} (pd : 0 < δ)
    (big : 4 ≤ I.card * δ^2) (g : A → F → ℝ) (h : ∀ a x, 0 ≤ g a x ∧ g a x ≤ 2) :
    ∃ u : F × F, (∑ a, deviation I u (g a)) ≤ FieldSize A * (FieldSize F * δ) := by
  have e : (∑ u, ∑ a, deviation I u (g a)) ≤
      ∑ _ : F × F, FieldSize A * (FieldSize F * δ) := by
    rw [sum_comm]
    refine (sum_le_sum (fun a _ => estimate_error pd big (h a))).trans_eq ?_
    simp [FieldSize,nsmul_eq_mul]
    ring
  obtain ⟨u,_,hu⟩ := exists_le_of_sum_le univ_nonempty e
  exact ⟨u,hu⟩

end
end ThinBinets
