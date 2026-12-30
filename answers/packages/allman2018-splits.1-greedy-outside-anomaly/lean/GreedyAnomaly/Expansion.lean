module

public import GreedyAnomaly.Priorities
public import GreedyAnomaly.Transfer

@[expose] public section
namespace GreedyAnomaly

theorem event_bounds {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∀ x, 0 ≤ mass x) (ht : ∑ x, mass x = 1) (p a : ℝ)
    (ho : (∑ x, if ok x then mass x else 0) = a)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hs : (∑ x, if ok x then mass x * f x else 0) = a * p) :
    a * p ≤ ∑ x, mass x * f x ∧ (∑ x, mass x * f x) ≤ a * p + (1 - a) := by
  constructor
  · rw [← hs]
    apply Finset.sum_le_sum
    intro x _
    split
    · exact le_rfl
    exact mul_nonneg (hm x) (hf x).1
  · rw [← hs, ← ho, ← ht, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    cases h : ok x
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, zero_add]
      simpa using mul_le_mul_of_nonneg_left (hf x).2 (hm x)
    · simp

theorem expanded_law {w : Witness} (hw : Margins w)
    {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (ok : Ω → Bool)
    (hm : ∀ x, 0 ≤ mass x) (ht : ∑ x, mass x = 1)
    {k : Nat} (survival budget : Fin k → ℝ)
    (hb : ∀ i, 0 ≤ budget i) (hc : ∑ i, budget i ≤ 1 / 1000)
    (hd : ∀ i, 0 ≤ survival i ∧ survival i ≤ 1)
    (he : ∀ i, 1 - survival i ≤ budget i)
    (ho : (∑ x, if ok x then mass x else 0) = ∏ i, survival i)
    (f : Event k → Ω → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (hs : ∀ i, (∑ x, if ok x then mass x * f i x else 0) =
      (∏ j, survival j) * ideal w i) :
    Priorities w (fun i => ∑ x, mass x * f i x) := by
  let a := ∏ i, survival i
  have ha : 1 - a ≤ 1 / 1000 :=
    (weighted_budget Finset.univ budget (fun i _ => hb i) survival
      (fun i _ => hd i) (fun i _ => he i)).trans hc
  have he' : a ≤ 1 := by
    change (∏ i, survival i) ≤ 1
    rw [← ho, ← ht]
    apply Finset.sum_le_sum
    intro x _
    split
    · exact le_rfl
    exact hm x
  have hg : (1 : ℝ) / 250 < (w.gap : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hw.1
    push_cast at this
    exact this
  apply mixture_stability hw _ (1 - a) (sub_nonneg.mpr he')
  · rw [sub_sub_cancel]
    nlinarith
  · intro i
    rw [sub_sub_cancel]
    exact event_bounds mass ok hm ht _ a ho _ (hf i) (hs i)

end GreedyAnomaly
