module

public import RareRoute.Moments

@[expose] public section

namespace RareRoute
open Finset Quartet

theorem affinity_identity {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    hellingerSq p q = 2 * (1 - affinity p q) := by
  calc
    _ = ∑ x, (p x + q x - 2 * (Real.sqrt (p x) * Real.sqrt (q x))) := by
      apply sum_congr rfl
      intro x _
      nlinarith [Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, hp.2, hq.2, ← mul_sum]
      unfold affinity
      ring

theorem iid_pair_bounds {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (m : ℕ) :
    (affinity p q ^ m)^2 / 4 ≤ pairRisk p q m ∧
      pairRisk p q m ≤ affinity p q ^ m / 2 := by
  have hwp (w : Fin m → X) : 0 ≤ productMass p w := prod_nonneg (fun i _ => hp.1 _)
  have hwq (w : Fin m → X) : 0 ≤ productMass q w := prod_nonneg (fun i _ => hq.1 _)
  have np : (∑ w : Fin m → X, productMass p w) = 1 := by
    rw [productMass_total, hp.2, one_pow]
  have nq : (∑ w : Fin m → X, productMass q w) = 1 := by
    rw [productMass_total, hq.2, one_pow]
  have lo := affinity_sq_le_twice_overlap _ _ hwp hwq np nq
  have hi := overlap_le_affinity _ _ hwp hwq
  rw [product_affinity _ _ m hp.1 hq.1] at lo hi
  unfold pairRisk optimalRisk
  constructor <;> linarith

theorem pair_lower {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (m : ℕ) :
    (1 - m * hellingerSq p q) / 4 ≤ pairRisk p q m := by
  have hn : 0 ≤ affinity p q := sum_nonneg (fun _ _ => by positivity)
  have h0 : 0 ≤ hellingerSq p q := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [affinity_identity p q hp hq] at h0 ⊢
  have hh := bernoulli_lower (1 - affinity p q) (by linarith) (by linarith) (2*m)
  rw [sub_sub_cancel, mul_comm 2 m, pow_mul] at hh
  push_cast at hh
  linarith [(iid_pair_bounds p q hp hq m).1]

theorem class_necessity {X T Θ : Type*} [Fintype X] [DecidableEq T]
    (P : Θ → X → ℝ) (label : Θ → T) (valid : ∀ t, IsLaw (P t))
    (m : ℕ) (d : (Fin m → X) → T) (δ : ℝ)
    (accuracy : ∀ t, classError (P t) (label t) d ≤ δ) :
    ∀ u v, label u ≠ label v → 1-4*δ ≤ m * hellingerSq (P u) (P v) := by
  intro u v h
  have htest : pairRisk (P u) (P v) m ≤
      (classError (P u) (label u) d + classError (P v) (label v) d) / 2 := by
    unfold pairRisk optimalRisk overlap classError
    rw [← sum_add_distrib]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
    apply sum_le_sum
    intro w _
    by_cases hu : d w = label u
    · simp [hu,h]
    · simp only [hu, ↓reduceIte]
      apply (min_le_left _ _).trans
      apply le_add_of_nonneg_right
      split
      · exact le_rfl
      · exact prod_nonneg (fun i _ => (valid v).1 _)
  linarith [pair_lower (P u) (P v) (valid u) (valid v) m, accuracy u, accuracy v]

theorem hellinger_triangle_sq {X : Type*} [Fintype X] (p q r : X → ℝ) :
    hellingerSq p q ≤ 2 * (hellingerSq p r + hellingerSq q r) := by
  unfold hellingerSq
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  nlinarith only [sq_nonneg (Real.sqrt (p x) + Real.sqrt (q x) - 2 * Real.sqrt (r x))]

theorem class_sufficiency {X T Θ : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq T] [Nonempty T] (P : Θ → X → ℝ) (label : Θ → T)
    (valid : ∀ t, IsLaw (P t)) (γ : ℝ) (hg : 0 < γ) (sep : Separated P label γ)
    (m : ℕ) (hm : 0 < m) :
    ∃ d : (Fin m → X) → T, ∀ t, classError (P t) (label t) d ≤
      4 * ((Fintype.card X : ℝ) - 1) / (m * γ) := by
  classical
  let near (w : Fin m → X) (t : Θ) := hellingerSq (P t) (empirical w) < γ / 4
  let d (w : Fin m → X) : T :=
    if h : ∃ t, near w t then label h.choose else Classical.arbitrary T
  refine ⟨d, ?_⟩
  intro t
  have correct (w) (h : near w t) : d w = label t := by
    have ex : ∃ u, near w u := ⟨t,h⟩
    simp only [d, dite_eq_left ex]
    by_contra wrong
    have h' := ex.choose_spec
    unfold near at h h'
    linarith [sep ex.choose t wrong, hellinger_triangle_sq (P ex.choose) (P t) (empirical w)]
  have bound : γ * classError (P t) (label t) d ≤
      4 * ∑ w : Fin m → X, productMass (P t) w * hellingerSq (P t) (empirical w) := by
    unfold classError
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro w _
    have hw : 0 ≤ productMass (P t) w := prod_nonneg (fun i _ => (valid t).1 _)
    split
    · have hn : 0 ≤ hellingerSq (P t) (empirical w) :=
        sum_nonneg (fun _ _ => sq_nonneg _)
      rw [mul_zero]
      positivity
    · next bad =>
      have hl : γ/4 ≤ hellingerSq (P t) (empirical w) := le_of_not_gt (mt (correct w) bad)
      nlinarith [mul_le_mul_of_nonneg_left hl hw]
  have h : γ * classError (P t) (label t) d ≤
      4 * (((Fintype.card X : ℝ) - 1) / m) :=
    bound.trans (mul_le_mul_of_nonneg_left (empirical_risk (P t) (valid t) m hm) (by norm_num))
  apply le_of_mul_le_mul_left _ hg
  refine h.trans_eq ?_
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  field_simp

theorem class_criterion {X T Θ : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq T] [Nonempty T] (P : Θ → X → ℝ) (label : Θ → T)
    (valid : ∀ t, IsLaw (P t)) :
    (∃ γ : ℝ, 0 < γ ∧ Separated P label γ) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ d : (Fin m → X) → T, ∀ t, classError (P t) (label t) d ≤ 1/8 := by
  constructor
  · rintro ⟨γ,hg,sep⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (32 * ((Fintype.card X : ℝ) - 1) / γ)
    have hn' := (div_lt_iff₀ hg).mp hn
    obtain ⟨d,hd⟩ := class_sufficiency P label valid γ hg sep (n+1) (by omega)
    refine ⟨n+1, by omega, d, fun t => (hd t).trans ?_⟩
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ)*γ)]
    push_cast
    linarith
  · rintro ⟨m,hm,d,hd⟩
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    refine ⟨(1/2:ℝ)/m, by positivity, ?_⟩
    intro u v h
    rw [div_le_iff₀ hp, mul_comm]
    linarith [class_necessity P label valid m d (1/8) hd u v h]

end RareRoute
