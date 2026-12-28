module

public import ExactCycleTest.Calibration
public import ExactCycleTest.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem sharp_threshold (a : ℝ) (n : ℕ) (y : Counts) (α : ℝ)
    (ha : a ≤ 1) (r : Counts → ℝ)
    (hr : ∀ c ∈ grid n, 0 ≤ r (obs n c))
    (he : ∀ c ∈ grid n, ratio a n (obs n c) ≤ ratio a n y → 1 ≤ r (obs n c))
    (h : ∀ p, cycleNull a p → randomized n p r ≤ α)
    (ha₀ : 0 ≤ a) : pValue a n y ≤ α := by
  obtain ⟨x, hx, hx', _⟩ := pValue_attained a n y ha
  rw [← hx', ← tail_identity _ _ x _ 0, trinomial_grid]
  refine le_trans ?_ (h (branch 0 x) ⟨0,x,hx.1,hx.2,rfl⟩)
  apply Finset.sum_le_sum
  intro c hc
  have hp := mass_nonneg n _ c (branch_simplex 0 (ha₀.trans hx.1) hx.2).1
  split
  · rename_i hh
    exact le_mul_of_one_le_left hp (he c hc hh)
  · exact mul_nonneg (hr c hc) hp

theorem square_bound (a : ℝ) (n : ℕ) (y : Counts) (α : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (m : ℕ) (b : ℕ → ℝ) (g : ℝ → ℝ)
    (hid : ∀ x ∈ Set.Icc a 1,
      α - bernstein n (tailControls a n (ratio a n y)) x = g x ^ 2 * bernstein m b x)
    (cover : ∀ x ∈ Set.Icc a 1, ∃ l r : ℝ, a ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ 1 ∧
        ∀ k, k ≤ m → 0 ≤ restrict m b l r k) :
    pValue a n y ≤ α := by
  obtain ⟨x, hx, he, _⟩ := pValue_attained a n y ha'
  rw [← he, ← sub_nonneg, hid x hx]
  refine mul_nonneg (sq_nonneg _) ?_
  obtain ⟨l,r,hl,hlx,hxr,hr,hb⟩ := cover x hx
  have hn : bernstein m (fun i => 0- b i) x ≤ 0 := by
    apply interval_bound _ _ l r _ _ (ha.trans hl) hlx hxr hr
    intro k hk
    rw [show restrict m (fun i => 0-b i) l r k =
      restrict m (fun _ => 0) l r k - restrict m b l r k from
        restrict_delta m k (fun _ => 0) b l r]
    have hz : restrict m (fun _ => 0) l r k = 0 := by simp [restrict]
    simpa [hz] using hb k hk
  simp only [zero_sub, bernstein, neg_mul, Finset.sum_neg_distrib, neg_nonpos] at hn
  exact hn

theorem screening_size {X J : Type*} [Fintype X] [Fintype J]
    (P : Law X) (n : J → ℕ) (p : J → CF) (Y : J → X → Counts)
    (α : J → ℝ) (screen : J → X → Bool) (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hn : ∀ j, 0 < n j) (hp : ∀ j, cycleNull a (p j)) (hα : ∀ j, 0 ≤ α j)
    (hm : ∀ j (f : Counts → ℝ), (∑ x, f (Y j x)*P.mass x) = randomized (n j) (p j) f)
    (hs : ∀ j x, screen j x = true → pValue a (n j) (Y j x) ≤ α j) :
    (∑ x, if ∃ j, screen j x = true then P.mass x else 0) ≤ ∑ j, α j := by
  let f (j : J) (y : Counts) := if pValue a (n j) y ≤ α j then (1:ℝ) else 0
  have hf (j : J) (x : X) : 0 ≤ f j (Y j x)*P.mass x := by
    apply mul_nonneg _ (P.nonneg x)
    unfold f
    split <;> norm_num
  refine le_trans (b := ∑ x, ∑ j, f j (Y j x)*P.mass x) ?_ ?_
  · apply Finset.sum_le_sum
    intro x _
    split
    · rename_i he
      obtain ⟨j,hj⟩ := he
      apply le_trans _ (Finset.single_le_sum (fun i _ => hf i x) (Finset.mem_univ j))
      simp [f, hs j x hj]
    · exact Finset.sum_nonneg fun j _ => hf j x
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [hm j (f j)]
    simpa [randomized, rejectProb, f, ite_mul] using
      exact_size a (n j) (p j) (α j) ha ha' (hn j) (hα j) (hp j)

theorem balanced_ratio (a : ℝ) (n m u v : ℕ)
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 < n) (hm : m ≤ n)
    (hu : u ≤ n-m) (hv : min u (n-m-u) ≤ v) (hw : v ≤ max u (n-m-u)) :
    branchRatio a n 0 (row n m u) ≤ branchRatio a n 0 (row n m v) := by
  let r (i : ℕ) := branchRatio a n 0 (row n m i)
  have eq : r (n-m-u) = r u := by
    have h : n - m - (n - m - u) = u := by omega
    simp [r,branchRatio,branchMLE,likelihood,branch,empirical,row,Fin.prod_univ_three,h]
    ring
  have pos : 0 < r v := row_ratio_positive a n m v 0 ha ha' hn hm (by omega)
  change r u ≤ r v
  by_contra! bad
  rcases le_total u (n-m-u) with h|h
  · exact (lt_irrefl (r v)) (strict_row_interval a (r v) n m u v (n-m-u) 0
      ha ha' pos hn hm (by omega) (by omega) (by omega) bad (bad.trans_eq eq.symm))
  · exact (lt_irrefl (r v)) (strict_row_interval a (r v) n m (n-m-u) v u 0
      ha ha' pos hn hm (by omega) (by omega) hu (bad.trans_eq eq.symm) bad)

theorem tail_monotone (a : ℝ) (n : ℕ) (y z : Counts) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (le : ratio a n y ≤ ratio a n z) : pValue a n y ≤ pValue a n z := by
  obtain ⟨x,hx,he,_⟩ := pValue_attained a n y ha'
  obtain ⟨_,_,_,hi⟩ := pValue_attained a n z ha'
  rw [←he]
  refine le_trans (bernstein_mono n (ha.trans hx.1) hx.2 ?_) (hi x hx)
  intro i _
  unfold tailControls
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ratio a n (row n i j) ≤ ratio a n y
  · rw [ite_eq_left h,ite_eq_left (h.trans le)]
  rw [ite_eq_right h]
  split
  · unfold binom
    positivity
  · exact le_rfl

theorem robust_screen {X J : Type*} [Fintype X] [Fintype J]
    (P : Law X) (n : J → ℕ) (p : J → CF) (Y Z : J → X → Counts)
    (α : J → ℝ) (screen : J → X → Bool) (a η : ℝ) (bad : X → Bool)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hn : ∀ j, 0 < n j) (hp : ∀ j, cycleNull a (p j)) (hα : ∀ j, 0 ≤ α j)
    (hm : ∀ j (f : Counts → ℝ), (∑ x, f (Y j x)*P.mass x) = randomized (n j) (p j) f)
    (he : (∑ x, if bad x then P.mass x else 0) ≤ η)
    (hz : ∀ j x, bad x = false → ratio a (n j) (Y j x) ≤ ratio a (n j) (Z j x))
    (hs : ∀ j x, screen j x = true → pValue a (n j) (Z j x) ≤ α j) :
    (∑ x, if ∃ j, screen j x = true then P.mass x else 0) ≤ η + ∑ j, α j := by
  let good (j : J) (x : X) := !bad x && screen j x
  have keep (j : J) (x : X) (h : good j x = true) : pValue a (n j) (Y j x) ≤ α j := by
    simp [good] at h
    exact (tail_monotone _ _ _ _ ha ha'.le (hz j x h.1)).trans (hs j x h.2)
  have size := screening_size P n p Y α good a ha ha' hn hp hα hm keep
  refine le_trans ?_ (add_le_add he size)
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases h : bad x
  · simp [good,h]
  · simp only [↓reduceIte]
    split
    · apply le_add_of_nonneg_right
      split <;> simp [P.nonneg]
    · exact add_nonneg (P.nonneg x) (by split <;> simp [P.nonneg])

end ExactCycleTest
