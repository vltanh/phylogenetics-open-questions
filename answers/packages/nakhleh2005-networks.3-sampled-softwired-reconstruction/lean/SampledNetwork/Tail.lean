module

public import SampledNetwork.Defs

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section


variable {Ω W P : Type} [Fintype Ω] [DecidableEq W] [Fintype P] [DecidableEq P]
  {m b : ℕ} {w : Fin m → Ω → ℝ} {β : ℝ}


def hits (e : Fin m → Ω → Prop) (sample : Fin m → Ω) : ℕ :=
  (univ.filter (fun i => e i (sample i))).card

lemma event_bound {p : Ω → ℝ} {g : Ω → Prop} {f : Ω → ℝ}
    (nonneg : ∀ x, 0 ≤ f x) (bound : ∀ x, g x → p x ≤ f x) :
    eventMass p g ≤ ∑ x, f x := by
  unfold eventMass
  exact le_trans (sum_le_sum fun x hx => bound x (mem_filter.mp hx).2)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => nonneg x)

omit [DecidableEq W] in
lemma event_union {p : Ω → ℝ} {g : Ω → Prop} (A : Finset W) (E : W → Ω → Prop)
    (nonneg : ∀ x, 0 ≤ p x) (cover : ∀ x, g x → ∃ z ∈ A, E z x)
    {c : ℝ} (bound : ∀ z ∈ A, eventMass p (E z) ≤ c) :
    eventMass p g ≤ (A.card : ℝ) * c := by
  let f (z : W) (x : Ω) := if E z x then p x else 0
  have pos (z : W) (x : Ω) : 0 ≤ f z x := by unfold f; split; exact nonneg _; exact le_rfl
  calc
    _ ≤ ∑ x, ∑ z ∈ A, f z x := by
      refine event_bound (fun _ => sum_nonneg fun _ _ => pos _ _) ?_
      intro x hx
      obtain ⟨z,hz,e⟩ := cover _ hx
      have a : p x = f z x := by simp [f,e]
      rw [a]
      exact single_le_sum (fun u _ => pos u x) hz
    _ = ∑ z ∈ A, ∑ x, f z x := sum_comm
    _ ≤ ∑ _ ∈ A, c := by
      refine sum_le_sum fun z hz => ?_
      simpa [eventMass,sum_filter,f] using bound z hz
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma product_bound {E : (Fin m → Ω) → Prop} (f : Fin m → Ω → ℝ) (c t : ℝ)
    (pos : ∀ i x, 0 ≤ f i x) (rate : ∀ i, (∑ x, f i x) ≤ Real.exp t)
    (bound : ∀ a, E a → (∏ i, w i (a i)) ≤ Real.exp c * ∏ i, f i (a i)) :
    productMass w E ≤ Real.exp (c + (m : ℝ) * t) := by
  calc
    _ ≤ ∑ a : Fin m → Ω, Real.exp c * ∏ i, f i (a i) :=
      event_bound (fun _ => mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => pos _ _)) bound
    _ = Real.exp c * ∏ i, ∑ x, f i x := by rw [← mul_sum,Fintype.prod_sum f]
    _ ≤ Real.exp c * ∏ _ : Fin m, Real.exp t :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pos _ _)
        (fun i _ => rate i)) (Real.exp_pos _).le
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,Real.exp_add,Real.exp_natCast_mul]

lemma clean_tail (e : Fin m → Ω → Prop) (nonneg : ∀ i x, 0 ≤ w i x)
    (total : ∀ i, (∑ x, w i x) = 1)
    (mass : ∀ i, β ≤ eventMass (w i) (e i)) :
    productMass w (fun a => hits e a ≤ 2 * 0) ≤ Real.exp (-(m : ℝ) * β) := by
  let f (i : Fin m) (x : Ω) := if e i x then 0 else w i x
  have pos (i : Fin m) (x : Ω) : 0 ≤ f i x := by unfold f; split; exact le_rfl; exact nonneg _ _
  have rate (i : Fin m) : (∑ x, f i x) ≤ Real.exp (-β) := by
    have eq : (∑ x, f i x) + eventMass (w i) (e i) = 1 := by
      rw [eventMass,sum_filter,← sum_add_distrib,← total i]
      apply sum_congr rfl
      intro x _
      unfold f
      split <;> simp
    linarith [mass i,Real.add_one_le_exp (-β)]
  rw [show -(m : ℝ) * β = 0 + (m : ℝ) * -β by ring]
  apply product_bound f 0 (-β) pos rate
  intro a ha
  have no : ∀ i, ¬e i (a i) := by
    intro i hi
    have pos' := card_pos.mpr (show (univ.filter (fun j => e j (a j))).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    exact (not_lt_of_ge ha) pos'
  simp [f,no]

lemma exp_tilt {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f (u : ℝ) := 1 - u + u^2 / 2 - Real.exp (-u)
  have deriv (u : ℝ) : HasDerivAt f (-1 + u + Real.exp (-u)) u := by
    have d := (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).add
      (((hasDerivAt_id' u).pow 2).div_const 2)).sub (hasDerivAt_id' u).neg.exp
    convert d using 1
    simp only [Pi.neg_apply]
    ring
  have mon : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun u => (deriv u).continuousAt).continuousOn
      (fun u _ => (deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u _
    rw [(deriv u).deriv]
    linarith [Real.add_one_le_exp (-u)]
  have z : f 0 ≤ f t := mon (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp [f] at z
  linarith

lemma tilted_tail (e : Fin m → Ω → Prop) (hβ : 0 < β)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (mass : ∀ i, β ≤ eventMass (w i) (e i)) (margin : 2 * (b : ℝ) < (m : ℝ) * β) :
    productMass w (fun a => hits e a ≤ 2 * b) ≤
      Real.exp (-((m : ℝ) * β - 2 * (b : ℝ)) ^ 2 / (2 * (m : ℝ) * β)) := by
  let μ := (m : ℝ) * β
  have mp : 0 < μ := lt_of_le_of_lt (by positivity) margin
  let t := (μ - 2 * (b : ℝ)) / μ
  have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr margin.le) mp.le
  let f (i : Fin m) (x : Ω) := w i x * Real.exp (if e i x then -t else 0)
  have pos (i : Fin m) (x : Ω) : 0 ≤ f i x := mul_nonneg (nonneg _ _) (Real.exp_pos _).le
  have rate (i : Fin m) : (∑ x, f i x) ≤ Real.exp ((-t + t^2/2) * β) := by
    have factor (x : Ω) : f i x = w i x +
        (Real.exp (-t) - 1) * (if e i x then w i x else 0) := by
      unfold f
      split
      · ring
      rw [Real.exp_zero]
      ring
    have eq : (∑ x, f i x) = 1 + (Real.exp (-t) - 1) * eventMass (w i) (e i) := by
      simp only [factor,sum_add_distrib,← mul_sum,total,eventMass,sum_filter]
    rw [eq]
    have neg := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr tp))
    have a := mul_le_mul_of_nonpos_left (mass i) neg
    have c := mul_le_mul_of_nonneg_right (exp_tilt tp) hβ.le
    linarith [Real.add_one_le_exp ((-t + t^2/2) * β)]
  have equal : -((m : ℝ) * β - 2 * (b : ℝ)) ^ 2 / (2 * (m : ℝ) * β) =
      t * (2 * (b : ℝ)) + (m : ℝ) * ((-t + t^2/2) * β) := by
    rw [mul_assoc (2:ℝ) (m:ℝ),mul_comm (-t + t^2/2),← mul_assoc (m:ℝ)]
    change -(μ - _) ^ 2 / (2 * μ) = t * _ + μ * _
    unfold t
    field_simp
    ring
  rw [equal]
  apply product_bound f _ _ pos rate
  intro a ha
  unfold f
  rw [prod_mul_distrib,← Real.exp_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_left_comm]
  apply le_mul_of_one_le_right (prod_nonneg fun _ _ => nonneg _ _)
  rw [← Real.exp_add,Real.one_le_exp_iff]
  have count : (hits e a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast ha
  change 0 ≤ t * (2 * (b:ℝ)) + (hits e a : ℝ) * -t
  nlinarith

end

end SampledNetwork
