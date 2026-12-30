module
public import ShiftSP.Fees
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {C A : Type}

theorem metric [Fintype C] (d : A → A → ℝ) (h : MetricCost d) :
    MetricCost (fun x y : C → A => ∑ c, d (x c) (y c)) := by
  have t (a b : A) : 0 ≤ d a b := by
    by_cases e : a = b
    · rw [e,h.zero]
    exact (h.pos _ _ e).le
  constructor
  · intro a b e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact lt_of_lt_of_le (h.pos _ _ hi) (single_le_sum
      (f := fun j => d (a j) (b j)) (fun _ _ => t _ _) (mem_univ i))
  · intro a
    simp [h.zero]
  · intro a b
    exact sum_congr rfl (fun c _ => h.sym _ _)
  · intro a b c
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => h.triangle _ _ _

theorem padColumn (w : ℕ → A) (n s i : ℕ) :
    pad w n s i = none ↔ ¬(s ≤ i ∧ i < s+n) := by
  unfold pad
  split <;> simp_all

theorem shiftId (w t : ℕ → A) (n s r : ℕ) (hn : 0 < n)
    (h : ∀ i, (pad w n s i = none ↔ pad t n r i = none)) : s = r := by
  have a := h s
  have b := h r
  simp only [padColumn] at a b
  omega

theorem placements (w : ℕ → A) (n : ℕ) (i : Fin (n+1)) :
    (pad w n 0 i.val = none ↔ i.val = n) ∧
    (pad w n 1 i.val = none ↔ i.val = 0) := by
  simp only [padColumn]
  omega

theorem compaction {I : Type} [Fintype I] [LinearOrder I]
    (T : Finset C) (keep : Finset C) (sub : keep ⊆ T)
    (d : Option A → Option A → ℝ) (zero : d none none = 0) (x : I → C → Option A)
    (empty : ∀ c ∈ T, c ∉ keep → ∀ i, x i c = none) :
    (∑ i, ∑ j, if i < j then ∑ c ∈ keep, d (x i c) (x j c) else 0) =
      ∑ i, ∑ j, if i < j then ∑ c ∈ T, d (x i c) (x j c) else 0 := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · apply sum_subset sub
    intro c hc ne
    rw [empty c hc ne i,empty c hc ne j,zero]
  rfl

theorem normalized [Fintype A] [Fintype C]
    (d : C → A → A → ℝ) (M : ℝ) (h : Table d M)
    {B : Type} [Fintype B] (σ : (C → A) → B) (w : ℝ) (hw : 0 ≤ w)
    {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    (eps : ℝ) (he : 0 < eps) (m : ℕ) (hm : 0 < m)
    (size : 256*((Fintype.card A : ℝ)*M^2+w^2) ≤ m*eps^2) (y : I → C → A) :
    let D := extra (vector d) σ w
    ∃ j : I, ∃ l : List I, l.length = m ∧ ∀ x : I → C → A,
      (∀ i, localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (x i) ≤
        localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (y i)) →
      score D x ≤ (1+eps)*score D y := by
  exact approx _ _ (validFee d M h σ w hw) eps he m hm size y

end ShiftSP
