module

public import DSelection.Process

@[expose] public section
namespace DSelection
open Finset

theorem more_derived {I : Type*} [Fintype I] (x y y' z : I → Bool)
    (inc : alleleOrder y y') :
    (patterns x y z).1 ≤ (patterns x y' z).1 ∧ (patterns x y' z).2 ≤ (patterns x y z).2 := by
  constructor <;> apply sum_le_sum <;> intro i _
  · by_cases h : x i = false ∧ y i = true ∧ z i = true
    · simp [h.1,h.2.1,h.2.2,inc i h.2.1]
    · simp [h]
  · by_cases h : y' i = false ∧ x i = true ∧ z i = true
    · have e : y i = false := by
        cases u : y i with
        | false => rfl
        | true => exact Bool.noConfusion (h.1.symm.trans (inc i u))
      simp [h.1,h.2.1,h.2.2,e]
    · simp [h]

theorem ratio_bounds (c : PatternCounts) : -1 ≤ ratioPayoff c ∧ ratioPayoff c ≤ 1 := by
  unfold ratioPayoff
  have a : 0 ≤ (c.1:ℝ) := by positivity
  have b : 0 ≤ (c.2:ℝ) := by positivity
  rcases (add_nonneg a b).eq_or_lt with h|h
  · rw [← h]
    norm_num
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

theorem ratio_monotone (c d : PatternCounts) (aa : c.1 ≤ d.1) (bb : d.2 ≤ c.2)
    (hc : c.1 + c.2 ≠ 0) (hd : d.1 + d.2 ≠ 0) :
    ratioPayoff c ≤ ratioPayoff d := by
  have a : 0 < (c.1:ℝ) + c.2 := by exact_mod_cast Nat.pos_of_ne_zero hc
  have b : 0 < (d.1:ℝ) + d.2 := by exact_mod_cast Nat.pos_of_ne_zero hd
  have prod : (c.1:ℝ)*d.2 ≤ (d.1:ℝ)*c.2 := by exact_mod_cast Nat.mul_le_mul aa bb
  rw [ratioPayoff,ratioPayoff,div_le_div_iff₀ a b]
  linarith

theorem centered_order (c d : PatternCounts) (aa : c.1 ≤ d.1) (bb : d.2 ≤ c.2)
    (f : ℝ → ℝ) (hf : Monotone f) (r : ℝ) (lo : f (-1) ≤ r) (hi : r ≤ f 1) :
    report f c - r * observed c ≤ report f d - r * observed d := by
  by_cases hc : c.1 + c.2 = 0
  · by_cases hd : d.1 + d.2 = 0
    · simp [report,observed,hc,hd]
    have a : d.2 = 0 := by omega
    have b : (d.1:ℝ) ≠ 0 := by exact_mod_cast (show d.1 ≠ 0 by omega)
    have e : ratioPayoff d = 1 := by simp [ratioPayoff,a,b]
    simp only [report,e,observed,hc,hd,↓reduceIte]
    linarith
  by_cases hd : d.1 + d.2 = 0
  · have a : c.1 = 0 := by omega
    have b : (c.2:ℝ) ≠ 0 := by exact_mod_cast (show c.2 ≠ 0 by omega)
    have e : ratioPayoff c = -1 := by simp [ratioPayoff,a,b]
    simp only [report,e,observed,hc,hd,↓reduceIte]
    linarith
  simp only [report,observed,hc,hd,↓reduceIte]
  linarith [hf (ratio_monotone c d aa bb hc hd)]

theorem conditional_monotone {S : Type*} [Fintype S] (p : S → ℝ) (hp : Law p)
    (C D : S → PatternCounts) (aa : ∀ x, (C x).1 ≤ (D x).1)
    (bb : ∀ x, (D x).2 ≤ (C x).2) (f : ℝ → ℝ) (hf : Monotone f)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg p (observed ∘ D)) :
    conditional p C f ≤ conditional p D f := by
  let r := conditional p C f
  have eq (t : ℝ) : avg p (fun x => report f (C x) - t * observed (C x)) =
      avg p (report f ∘ C) - t * avg p (observed ∘ C) :=
    avg_center p (report f ∘ C) (observed ∘ C) t
  have lo : f (-1) ≤ r := by
    apply (le_div_iff₀ a).mpr
    rw [← sub_nonneg, ← eq]
    apply sum_nonneg
    intro x _
    apply mul_nonneg (hp.1 x)
    have h := hf (ratio_bounds (C x)).1
    simp only [report,observed]
    split <;> linarith
  have hi : r ≤ f 1 := by
    apply (div_le_iff₀ a).mpr
    rw [← sub_nonpos, ← eq]
    apply sum_nonpos
    intro x _
    apply mul_nonpos_of_nonneg_of_nonpos (hp.1 x)
    have h := hf (ratio_bounds (C x)).2
    simp only [report,observed]
    split <;> linarith
  have e := avg_mono p _ _ hp.1 (fun x => centered_order (C x) (D x) (aa x) (bb x) f hf r lo hi)
  rw [eq, show r * avg p (observed ∘ C) = avg p (report f ∘ C) from
    div_mul_cancel₀ _ a.ne', sub_self] at e
  apply (le_div_iff₀ b).mpr
  rw [← sub_nonneg, ← avg_center]
  exact e

theorem directional_response {I S : Type*} [Fintype I] [Fintype S] (p : S → ℝ) (hp : Law p)
    (x y y' z : S → I → Bool) (inc : ∀ s, alleleOrder (y s) (y' s))
    (f : ℝ → ℝ) (hf : Monotone f)
    (a : 0 < avg p (fun s => observed (patterns (x s) (y s) (z s))))
    (b : 0 < avg p (fun s => observed (patterns (x s) (y' s) (z s)))) :
    conditional p (fun s => patterns (x s) (y s) (z s)) f ≤
      conditional p (fun s => patterns (x s) (y' s) (z s)) f := by
  apply conditional_monotone p hp _ _ _ _ f hf a b
  · intro s
    exact (more_derived _ _ _ _ (inc s)).1
  · intro s
    exact (more_derived _ _ _ _ (inc s)).2


theorem ratio_uninformative (c : PatternCounts) (h : c.1 + c.2 = 0) :
    ratioPayoff c = 0 := by
  rw [ratioPayoff, ← Nat.cast_add,h]
  simp

theorem conditional_tail_order {S : Type*} [Fintype S] (p : S → ℝ) (hp : Law p)
    (C D : S → PatternCounts) (aa : ∀ x, (C x).1 ≤ (D x).1)
    (bb : ∀ x, (D x).2 ≤ (C x).2) (r : ℝ)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg p (observed ∘ D)) :
    conditional p C (fun t => if r ≤ t then 1 else 0) ≤
      conditional p D (fun t => if r ≤ t then 1 else 0) := by
  apply conditional_monotone p hp _ _ aa bb _ _ a b
  intro x y le
  dsimp only
  split_ifs <;> linarith

end DSelection
