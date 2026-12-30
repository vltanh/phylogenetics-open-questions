module

public import MigrationCounts.TruncationDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

theorem ratio_bound (l a u p b q : ℝ) (hl : 0 ≤ l) (ha : l ≤ a) (hu : a ≤ u)
    (hp : 0 < p) (hb : p ≤ b) (hq : b ≤ q) (h : a ≤ b) :
    Encloses (l / q) (a / b) (min 1 (u / p)) := by
  have hb' := hp.trans_le hb
  have ha' := hl.trans ha
  exact ⟨div_nonneg hl (hb'.le.trans hq), div_le_div₀ ha' ha hb' hq,
    le_min ((div_le_one hb').mpr h) (div_le_div₀ (ha'.trans hu) hu hp hb), min_le_left _ _⟩

theorem ascertainment (l a u l₀ a₀ u₀ l₁ a₁ u₁ : ℝ) (h : Encloses l a u)
    (h₀ : Encloses l₀ a₀ u₀) (h₁ : Encloses l₁ a₁ u₁)
    (hd : u₀ + u₁ < 1) (ht : a + a₀ + a₁ ≤ 1) :
    Encloses (l / (1-l₀-l₁)) (a / (1-a₀-a₁)) (min 1 (u / (1-u₀-u₁))) := by
  apply ratio_bound l a u _ _ _ h.1 h.2.1 h.2.2.1 (by linarith)
  · linarith [h₀.2.2.1,h₁.2.2.1]
  · linarith [h₀.2.1,h₁.2.1]
  · linarith

theorem panel {I : Type*} (s : Finset I) (l a u : I → ℝ)
    (h : ∀ i ∈ s, Encloses (l i) (a i) (u i)) :
    Encloses (∏ i ∈ s, l i) (∏ i ∈ s, a i) (∏ i ∈ s, u i) := by
  have hl := fun i hi => (h i hi).1
  have ha := fun i hi => (hl i hi).trans (h i hi).2.1
  exact ⟨prod_nonneg hl, prod_le_prod₀ hl (fun i hi => (h i hi).2.1),
    prod_le_prod₀ ha (fun i hi => (h i hi).2.2.1),
    prod_le_one₀ (fun i hi => (ha i hi).trans (h i hi).2.2.1) (fun i hi => (h i hi).2.2.2)⟩

theorem posterior {I : Type*} [Fintype I] (prior l a u : I → ℝ)
    (hp : ∀ i, 0 ≤ prior i) (h : ∀ i, Encloses (l i) (a i) (u i))
    (hd : 0 < ∑ i, prior i * l i) (i : I) :
    Encloses (prior i * l i / ∑ j, prior j * u j) (prior i * a i / ∑ j, prior j * a j)
      (min 1 (prior i * u i / ∑ j, prior j * l j)) := by
  have hl := fun j => mul_le_mul_of_nonneg_left (h j).2.1 (hp j)
  have hu := fun j => mul_le_mul_of_nonneg_left (h j).2.2.1 (hp j)
  exact ratio_bound _ _ _ _ _ _ (mul_nonneg (hp i) (h i).1) (hl i) (hu i) hd
    (sum_le_sum (fun j _ => hl j)) (sum_le_sum (fun j _ => hu j))
    (single_le_sum (fun j _ => (mul_nonneg (hp j) (h j).1).trans (hl j)) (mem_univ i))

end MigrationCounts
