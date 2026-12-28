module

public import DisplayedAssignment.RiskDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

theorem fit_size {Ω H : Type} [Fintype Ω] [Fintype H]
    (P : H → Ω → ℝ) (hn : ∀ e x, 0 ≤ P e x) (ht : ∀ e, ∑ x, P e x = 1)
    (p : Ω → ℝ) (c ρ : ℝ) (hc : 0 ≤ c) (h : H) (hproxy : ∀ x, ρ * p x ≤ P h x)
    (reject : Ω → Prop) (hr : ∀ x, reject x → ¬ kept P c h x) :
    c * ρ * chance p reject ≤ Fintype.card H := by
  unfold chance
  rw [mul_sum]
  calc
    _ ≤ ∑ x, ∑ e, P e x := by
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i hx
        have he := hr x hx
        unfold kept at he
        push Not at he
        obtain ⟨e, he⟩ := he
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hproxy x) hc).trans
          (he.le.trans (single_le_sum (fun j _ => hn j x) (mem_univ e)))
      · rw [mul_zero]
        exact sum_nonneg fun e _ => hn _ _
    _ = _ := by rw [sum_comm]; simp [ht]

theorem fit_power {Ω H : Type} [Fintype Ω]
    (P : H → Ω → ℝ) (hn : ∀ e x, 0 ≤ P e x) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ) (h : H) (hproxy : ∀ x, ρ * p x ≤ P h x)
    (bad : Finset H) (miss : Ω → Prop) (hm : ∀ x, miss x → ∃ e ∈ bad, kept P c e x) :
    chance p miss ≤ Real.sqrt (c / ρ) * ∑ e ∈ bad, affinity p (P e) := by
  unfold chance affinity
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i hx
    obtain ⟨e, he, hk⟩ := hm x hx
    have hx' : p x ≤ (c / ρ) * P e x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
      exact (hproxy x).trans (hk h)
    have hc' := div_nonneg hc hρ.le
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (single_le_sum (fun i _ => Real.sqrt_nonneg (p x * P i x)) he) (Real.sqrt_nonneg (c / ρ)))
    rw [← Real.sqrt_mul hc', Real.le_sqrt (hp x) (mul_nonneg hc' (mul_nonneg (hp x) (hn e x)))]
    nlinarith [mul_le_mul_of_nonneg_left hx' (hp x)]
  · exact mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem best_kept {H Ω : Type} (P : H → Ω → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (x : Ω) (h : H) (hp : 0 ≤ P h x) (hb : ∀ e, P e x ≤ P h x) :
    kept P c h x := by
  exact fun e => (hb e).trans (le_mul_of_one_le_left hp hc)

theorem columns_total {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (ht : ∑ x, p x = 1)
    (n : ℕ) : ∑ x, columns p n x = 1 := by
  unfold columns
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => p x)]
  simp [ht]

theorem affinity_columns {Ω : Type} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (n : ℕ) :
    affinity (columns p n) (columns q n) = affinity p q ^ n := by
  unfold affinity columns
  have h := Fintype.prod_sum (fun (_ : Fin n) x => Real.sqrt (p x * q x))
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  rw [← prod_mul_distrib, Real.sqrt_prod _ (fun i _ => mul_nonneg (hp _) (hq _))]

theorem affinity_strict {Ω : Type} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ht : ∑ x, p x = 1) (hu : ∑ x, q x = 1) (hne : p ≠ q) :
    affinity p q < 1 := by
  have h (x : Ω) : 2 * Real.sqrt (p x * q x) ≤ p x + q x := by
    rw [Real.sqrt_mul (hp x)]
    nlinarith [sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)),
      Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have h' : 2 * Real.sqrt (p y * q y) < p y + q y := by
    rw [Real.sqrt_mul (hp y)]
    have hne' := mt (Real.sqrt_inj (hp y) (hq y)).mp hy
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne'),
      Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)]
  have hs := sum_lt_sum (s := univ) (fun x _ => h x) ⟨y, mem_univ _, h'⟩
  rw [← mul_sum, sum_add_distrib, ht, hu] at hs
  unfold affinity
  linarith

theorem decision_floor {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) (d : Ω → Bool) :
    ∑ x, min (p x) (q x) ≤ decisionError p q d ∧
      ∃ b, decisionError p q b = ∑ x, min (p x) (q x) := by
  constructor
  · refine sum_le_sum fun x _ => ?_
    split <;> simp
  · refine ⟨fun x => decide (p x ≤ q x), ?_⟩
    refine sum_congr rfl fun x _ => ?_
    simp [min_def]

end DisplayedAssignment
