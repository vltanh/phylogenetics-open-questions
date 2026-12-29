module

public import AggregateSplits.Circle

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem bellman_exists (weights : ℕ → ℕ → ℝ) (n : ℕ) :
    ∃ table, BellmanMax weights table n := by
  let P := fun i j : ℕ => ((range n) ×ˢ (range n)).powerset.filter (IntervalTriangulation i j)
  let f := fun S : Finset (ℕ × ℕ) => ∑ a ∈ S, weights a.1 a.2
  let B := fun i j : ℕ => ∃ U, IntervalTriangulation i j U ∧
      ∀ T, IntervalTriangulation i j T → f T ≤ f U
  have he (i j : ℕ) (hi : i < j) (hj : j < n) : B i j := by
    have hm (T : Finset (ℕ × ℕ)) (ht : IntervalTriangulation i j T) : T ∈ P i j := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ht⟩
      intro a ha
      have := diagonal_bounds ht ha
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    obtain ⟨T,hT,_⟩ := completion i j ∅ hi (by simp) (by simp)
    obtain ⟨U,hU,hmax⟩ := exists_max_image (P i j) f ⟨_,hm T hT⟩
    exact ⟨U,(mem_filter.mp hU).2,fun T ht => hmax T (hm T ht)⟩
  let U := fun i j : ℕ => if h : B i j then Classical.choose h else ∅
  have hU (i j : ℕ) (hi : i < j) (hj : j < n) :
      IntervalTriangulation i j (U i j) ∧ ∀ T, IntervalTriangulation i j T → f T ≤ f (U i j) := by
    simp only [U, dite_eq_left (he i j hi hj)]
    exact Classical.choose_spec (he i j hi hj)
  refine ⟨fun i j => f (U i j),?_,?_⟩
  · intro i hi
    have h := triangle_card _ _ _ (hU i _ (Nat.lt_succ_self i) hi).1
    rw [show i+1-i-1=0 by omega, card_eq_zero] at h
    simp [f,h]
  intro i j hij hj
  have h (k : ℕ) (hik : i < k) (hkj : k < j) :
      weights i j + f (U i k) + f (U k j) ≤ f (U i j) := by
    have hl := (hU i k hik (by omega)).1
    have hr := (hU k j hkj hj).1
    have h' := (hU i j (by omega) hj).2 _ (.split hik hkj hl hr)
    unfold f at h'
    rw [triangle_sum hl hr hik hkj] at h'
    exact h'
  refine ⟨h, ?_⟩
  suffices h' : ∀ T, IntervalTriangulation i j T →
      ∃ k, i < k ∧ k < j ∧ f T ≤ weights i j + f (U i k) + f (U k j) by
    obtain ⟨k,hik,hkj,h'⟩ := h' _ (hU i j (by omega) hj).1
    exact ⟨k,hik,hkj,le_antisymm (h _ hik hkj) h'⟩
  intro T ht
  cases ht with
  | side => omega
  | @split _ k _ _ _ hik hkj hl hr =>
    refine ⟨k,hik,hkj,?_⟩
    exact (triangle_sum hl hr hik hkj weights).trans_le
      (add_le_add (add_le_add le_rfl ((hU _ _ hik (by omega)).2 _ hl))
        ((hU _ _ hkj hj).2 _ hr))

theorem optimal_score {E : Type*} [Fintype E] [DecidableEq E]
    (n : ℕ) (hn : 4 ≤ n) (D : E ↪ ℕ × ℕ) (hD : labels n D)
    (F : CompletionFamily E) (hc : triangular n D F)
    (y : E → ℝ) (weights table : ℕ → ℕ → ℝ)
    (base : weights 0 (n-1) = 0) (cost : ∀ e, weights (D e).1 (D e).2 = w (y e))
    (hb : BellmanMax weights table n) :
    aggregate F y = (∑ i, w (y i)) - table 0 (n-1) := by
  have he (S : Finset E) :
      (∑ a ∈ insert (0,n-1) (S.map D), weights a.1 a.2) = ∑ i ∈ S, w (y i) := by
    have h0 : (0,n-1) ∉ S.map D := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_map.mp h
      exact ((hD _).mp ⟨i,rfl⟩).2.2 hi
    rw [sum_insert h0, base, zero_add, sum_map]
    exact sum_congr rfl (fun i _ => cost i)
  obtain ⟨ha, T, ht, hv⟩ := weighted_interval_dp _ _ _ 0 (n-1) hb (by omega) (by omega)
  obtain ⟨S, hs, rfl⟩ := lifted hn hD hc ht
  rw [he] at hv
  obtain ⟨U, hu, hx, hm⟩ := aggregate_min (family := F) ⟨S,hs⟩ y
  have h := ha _ ((hc _).mp hu)
  rw [he] at h
  rw [hx]
  linarith [hm S hs, off_total y U, off_total y S]

end AggregateSplits
