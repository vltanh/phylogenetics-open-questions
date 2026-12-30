module

public import HorizontalHybrid.Minimum

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {K m r M : ℕ} {a L b w v u s t : ℝ} {x y : Parameters m r} {i : Fin 3}
  {p p' q q' : QRow}

lemma partial_sum {n N : ℕ} (f : Fin n → ℝ) (h : ∀ i, f i ≤ b) (w : 0 ≤ b)
    (v : n ≤ N) : ∑ i, f i ≤ (N : ℝ) * b := by
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans (by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast v) w)

lemma round_model {mmax rmax : ℕ} {δℓ δγ : ℝ} {S B : Finset ℝ}
    (hx : InBox a L x) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ) (hm : m ≤ mmax) (hr : r ≤ rmax) :
    ∃ y, OnGrid S B y ∧ gap y x ≤ 6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ := by
  choose f p q using fun i => hS.2 _ (hx.1 i)
  choose g u v using fun i => hB.2 _ (hx.2 i)
  refine ⟨⟨f,g⟩,⟨p,u⟩,?_⟩
  simp only [gap,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (partial_sum _ (fun i => by rw [abs_sub_comm];exact q i) hδℓ hm) (by norm_num))
    (mul_le_mul_of_nonneg_left
    (partial_sum _ (fun i => by rw [abs_sub_comm];exact v i) hδγ hr) (by norm_num))

/-- `thm:loggrid` The logarithmic bound controls a minimum over the whole list. -/
theorem Proof.log_grid {T : Type*} [Fintype T] [Nonempty T]
    {K M mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (model : ComponentModels T K M a L) (c : QuartetTable K)
    (hc : IsCF K c) (haL : a ≤ L)
    (hm : ∀ t, model.m t ≤ mmax) (hr : ∀ t, model.r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (model.m t₀) (model.r t₀))
        (x₁ : Parameters (model.m t₁) (model.r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), InBox a L y →
        deviance K c ((model.law t₀).cf x₀) ≤ deviance K c ((model.law t).cf y)) ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), OnGrid S B y →
        deviance K c ((model.law t₁).cf x₁) ≤ deviance K c ((model.law t).cf y)) ∧
      0 ≤ deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ∧
      deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ≤
        100 * (K : ℝ) * Real.log
          (1 + (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) / floorCF M L) := by
  have ns := Set.nonempty_Icc.mpr haL
  have nb := Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨t,x,hx,q⟩ := family_min model hc isCompact_Icc isCompact_Icc ns nb
    (Set.Subset.refl _) (Set.Subset.refl _)
  obtain ⟨u,m,_⟩ := hS.2 a ⟨le_refl _,haL⟩
  obtain ⟨v,n,_⟩ := hB.2 0 (by constructor <;> norm_num)
  obtain ⟨t',x',hx',q'⟩ := family_min model hc (finite_toSet S).isCompact
    (finite_toSet B).isCompact ⟨u,m⟩ ⟨v,n⟩ (fun _ d => hS.1 _ d) (fun _ d => hB.1 _ d)
  have inside {l k} {z : Parameters l k} (p : OnGrid S B z) : InBox a L z :=
    ⟨fun i => hS.1 _ (p.1 i),fun j => hB.1 _ (p.2 j)⟩
  refine ⟨t,t',x,x',hx,hx',q,q',sub_nonneg.mpr (q _ _ (inside hx')),?_⟩
  obtain ⟨y,hy,g⟩ := round_model hx hS hB hδℓ hδγ (hm t) (hr t)
  apply le_trans (sub_le_sub (q' t y hy) le_rfl)
  apply le_trans (le_abs_self _)
  refine (score_change (model.law t) hc (inside hy) hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (gap_nonneg y x) (floor_pos M L).le))
    (add_le_add_right (div_le_div_of_nonneg_right g (floor_pos M L).le) _)

/-- `thm:grid` The linear error guarantee follows by flattening the logarithm. -/
theorem Proof.grid_error {T : Type*} [Fintype T] [Nonempty T]
    {K M mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (model : ComponentModels T K M a L) (c : QuartetTable K)
    (hc : IsCF K c) (_ha : 0 < a) (haL : a ≤ L)
    (hm : ∀ t, model.m t ≤ mmax) (hr : ∀ t, model.r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (model.m t₀) (model.r t₀))
        (x₁ : Parameters (model.m t₁) (model.r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), InBox a L y →
        deviance K c ((model.law t₀).cf x₀) ≤ deviance K c ((model.law t).cf y)) ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), OnGrid S B y →
        deviance K c ((model.law t₁).cf x₁) ≤ deviance K c ((model.law t).cf y)) ∧
      0 ≤ deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ∧
      deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ≤
        300 * (K : ℝ) * Real.exp (6 * (M : ℝ) * L) *
          (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) := by
  obtain ⟨t,t',x,x',hx,hx',q,q',d,g⟩ :=
    Proof.log_grid model c hc haL hm hr hδℓ hδγ S B hS hB
  exact ⟨t,t',x,x',hx,hx',q,q',d,g.trans (flatten_bound K M L (by positivity))⟩

/-- `thm:scheduled` A first-coalescence search needs no supplied CF certificate. -/
theorem Proof.scheduled_grid {T : Type*} [Fintype T] [Nonempty T]
    {K mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (m r : T → ℕ) (z : ∀ t, Schedule K (m t) (r t)) (c : QuartetTable K)
    (hc : IsCF K c) (ha : 0 ≤ a) (haL : a ≤ L)
    (hm : ∀ t, m t ≤ mmax) (hr : ∀ t, r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (m t₀) (r t₀))
        (x₁ : Parameters (m t₁) (r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (m t) (r t)), InBox a L y →
        deviance K c (scheduledCF (z t₀) x₀) ≤ deviance K c (scheduledCF (z t) y)) ∧
      (∀ (t : T) (y : Parameters (m t) (r t)), OnGrid S B y →
        deviance K c (scheduledCF (z t₁) x₁) ≤ deviance K c (scheduledCF (z t) y)) ∧
      0 ≤ deviance K c (scheduledCF (z t₁) x₁) - deviance K c (scheduledCF (z t₀) x₀) ∧
      deviance K c (scheduledCF (z t₁) x₁) - deviance K c (scheduledCF (z t₀) x₀) ≤
        100 * (K : ℝ) * Real.log
          (1 + (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) / floorCF mmax L) := by
  have bound (t) (x : Parameters (m t) (r t)) (h : InBox a L x) (q i) :
      floorCF mmax L ≤ scheduledCF (z t) x q i := by
    apply le_trans _ ((Proof.scheduled_law (z t) ha x x h h).2.1 q i)
    unfold floorCF
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have v : (m t : ℝ) ≤ mmax := by exact_mod_cast hm t
    exact mul_le_mul_of_nonneg_right (by linarith) (ha.trans haL)
  let model : ComponentModels T K mmax a L :=
    ⟨m,r,fun t => ⟨scheduledCF (z t),
      fun x h => (Proof.scheduled_law _ ha x x h h).1,bound t,
      fun x y h d => (Proof.scheduled_law _ ha x y h d).2.2⟩⟩
  exact Proof.log_grid model c hc haL hm hr hδℓ hδγ S B hS hB

end
end HorizontalHybrid
