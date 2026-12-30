module

public import SweepTracts.Alive

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem stopped_decomp (P : A → A → ℝ) (h : rowLaw P) (x y : A) (f : A → ℝ) :
    stopped P (fun i _ => f i) x y + (∑ i, P x i * P y i * f i) =
      ∑ i, P x i * f i := by
  rw [stopped, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : A) : P x i * P y j * (if i = j then (0:ℝ) else f i) =
      P x i * P y j * f i - (if i = j then P x i * P y i * f i else 0) := by
    by_cases hh : i = j <;> simp [hh]
  simp_rw [he,Finset.sum_sub_distrib,Fintype.sum_ite_eq,← Finset.sum_mul,← Finset.mul_sum,
    h.2, mul_one]
  ring

theorem merge_split (P : A → A → ℝ) (h : rowLaw P) (g : A → Bool) (x y : A) :
    stopped P (fun _ _ => 1) x y + merged P g true x y + merged P g false x y = 1 := by
  have h₀ := stopped_decomp P h x y (fun _ => 1)
  simp only [mul_one,h.2] at h₀
  rw [add_assoc,merged,merged,← Finset.sum_add_distrib]
  refine Eq.trans ?_ h₀
  congr 1
  exact Finset.sum_congr rfl fun i _ => by cases he : g i <;> simp [bit,he]

theorem cumulative (P : ℕ → A → A → ℝ) (g : ℕ → A → Bool) (x y : A) (n : ℕ)
    (hp : ∀ i < n, rowLaw (P i)) :
    alive P x y n (fun _ _ => 1) + mergers P g x y true n + mergers P g x y false n = 1 := by
  induction n with
  | zero => simp [alive,mergers]
  | succ n ih =>
    let F := merged (P n) (g (n+1))
    let H := stopped (P n) (fun _ _ => 1)
    have h : (fun i j => H i j + F true i j + F false i j) = (fun _ _ => (1:ℝ)) :=
      funext fun i => funext fun j => merge_split (P n) (hp _ (by omega)) _ _ _
    have he := congrArg (alive P x y n) h
    rw [alive_add,alive_add] at he
    have hm := ih (fun i hi => hp _ (by omega))
    unfold F H at he
    unfold mergers at hm ⊢
    rw [alive,Finset.sum_range_succ,Finset.sum_range_succ]
    linarith only [he,hm]

omit [DecidableEq A] [Fintype A] in
theorem bit_range (g : A → Bool) (c : Bool) (i : A) : 0 ≤ bit g c i ∧ bit g c i ≤ 1 := by
  unfold bit
  split <;> norm_num

omit [DecidableEq A] in
theorem bit_fraction (g : A → Bool) (c : Bool) :
    0 ≤ frequency g c ∧ frequency g c ≤ 1 := by
  have h₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (bit_range g c i).1
  refine ⟨div_nonneg h₀ (Nat.cast_nonneg _),?_⟩
  have h₁ : (∑ i, bit g c i) ≤ Fintype.card A := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (bit_range g c i).2
  unfold frequency
  exact div_le_one_of_le₀ h₁ (Nat.cast_nonneg _)

omit [DecidableEq A] in
theorem selected_class (t : ℝ) (g h : A → Bool) (i : A) (c : Bool)
    (hg : 0 < ∑ x, bit h (g i) x) :
    (∑ j, selectedRow t g h i j * bit h c j) =
      t * bit g c i + (1-t)*frequency h c := by
  have he (j) : bit h (g i) j * bit h c j = bit h (g i) j * bit g c i := by
    unfold bit
    by_cases hh : h j = g i <;> simp [hh]
  simp only [selectedRow,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  · simp only [div_mul_eq_mul_div,mul_assoc,he,← Finset.sum_div,← Finset.mul_sum,
      ← Finset.sum_mul]
    field_simp
  · unfold frequency
    ring

omit [DecidableEq A] in
theorem selected_stochastic (t : ℝ) (g h : A → Bool) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hg : ∀ i, 0 < ∑ x, bit h (g i) x) : rowLaw (selectedRow t g h) := by
  constructor
  · intro i j
    exact add_nonneg (div_nonneg (mul_nonneg ht (bit_range ..).1) (hg i).le)
      (div_nonneg (sub_nonneg.mpr ht') (Nat.cast_nonneg _))
  · intro i
    let : Nonempty A := ⟨i⟩
    have h₀ : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have h₁ := hg i
    simp only [selectedRow,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    ring

omit [DecidableEq A] in
theorem common_merger (t : ℝ) (g h : A → Bool) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hg : ∀ i, 0 < ∑ x, bit h (g i) x) (c : Bool) (m : ℝ)
    (hm : 0 < m) (hc : m/(Fintype.card A:ℝ) < frequency h c) (x y : A) :
    merged (selectedRow t g h) h c x y ≤ 1/m := by
  let : Nonempty A := ⟨x⟩
  have h₀ : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold frequency at hc
  have h₁ := (div_lt_div_iff_of_pos_right h₀).mp hc
  have h₂ : (∑ i, bit h c i) ≤ Fintype.card A :=
    (div_le_one h₀).mp (bit_fraction h c).2
  have h₃ := selected_stochastic t g h ht ht' hg
  have hl (i) : selectedRow t g h y i * bit h c i ≤ 1/m := by
    by_cases hi : h i = c
    · rw [show bit h c i = 1 by simp [bit,hi],mul_one]
      refine le_trans (b := t/m+(1-t)/m) ?_ (by rw [← add_div,add_sub_cancel])
      apply add_le_add _ (div_le_div_of_nonneg_left (sub_nonneg.mpr ht') hm (h₁.le.trans h₂))
      by_cases hgc : g y = c
      · rw [hgc,show bit h c i = 1 by simp [bit,hi],mul_one]
        exact div_le_div_of_nonneg_left ht hm h₁.le
      · rw [show bit h (g y) i = 0 by simp [bit,hi,Ne.symm hgc],mul_zero,zero_div]
        positivity
    · simp only [bit,ite_eq_right hi,mul_zero]
      positivity
  refine le_trans (b := ∑ i, selectedRow t g h x i * (1/m)) ?_ (by
    rw [← Finset.sum_mul,h₃.2,one_mul])
  simp only [merged,mul_assoc]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (h₃.1 x i)

end SweepTracts
