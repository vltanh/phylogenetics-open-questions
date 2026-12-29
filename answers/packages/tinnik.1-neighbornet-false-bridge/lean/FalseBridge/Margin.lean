module

public import FalseBridge.Recovery

@[expose] public section

namespace FalseBridge

set_option maxHeartbeats 1200000 in
theorem row_gap {X : Type*} [DecidableEq X]
    (A : Finset X) (q : Fin 4 → X) (p : Law) (hp : Legal p) (δ : ℚ)
    (sep : ∀ j, p j = 1 ∨ p j ≤ 1 - δ) (bad : ¬ respects A q p) :
    payment A q p + 4 * δ ≤ maximumRow A q := by
  obtain ⟨_,_,_,hs⟩ := hp
  have f (i : Fin 3) : p i ≠ 1 → p i ≤ 1 - δ := (sep i).resolve_left
  by_cases a : q 0 ∈ A <;> by_cases b : q 1 ∈ A <;>
    by_cases c : q 2 ∈ A <;> by_cases d : q 3 ∈ A <;>
    norm_num [payment, maximumRow, respects, blockHits, crosses, incidence, a,b,c,d] at bad <;>
    norm_num [payment, maximumRow, blockHits, crosses, incidence, a,b,c,d] <;>
    first | linarith [f 0 bad] | linarith [f 1 bad] | linarith [f 2 bad]

theorem cut_threshold {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i))
    (δ : ℚ) (sep : ∀ i j, p i j = 1 ∨ p i j ≤ 1 - δ) (estimate : ℚ)
    (error : |estimate - cutSum A (matrix q p)| < 2 * δ) :
    (∑ i, maximumRow A (q i)) - 2 * δ < estimate ↔ ∀ i, respects A (q i) (p i) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp error
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨i,hi⟩ := hbad
    have hk : maximumRow A (q i) - payment A (q i) (p i) ≤
        ∑ j, (maximumRow A (q j) - payment A (q j) (p j)) :=
      Finset.single_le_sum (f := fun j => maximumRow A (q j) - payment A (q j) (p j))
        (fun j _ => sub_nonneg.mpr (row_bound A (q j) (p j) (hp j)).1)
        (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, ← matrix_cut] at hk
    linarith [row_gap A (q i) (p i) (hp i) δ (sep i) hi]
  · intro h
    have he := (cut_characterization A q p hp).2.mpr h
    unfold saturated at he
    linarith

set_option maxHeartbeats 850000 in
theorem example_cut_audit :
    cutSum {0,1} distanceTable = 144 ∧ cutSum {2,4} distanceTable = 134 := by
  norm_num [cutSum, Fin.sum_univ_succ, incidence, distanceTable, Matrix.cons_val]

set_option maxHeartbeats 1200000 in
theorem matrix_deficit {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i)) :
    (∑ i, maximumRow A (q i)) - cutSum A (matrix q p) =
      ∑ i, if blockHits A (q i) = 2 then
        4 * (1 - p i (if q i 0 ∈ A ↔ q i 1 ∈ A then 0 else
          if q i 0 ∈ A ↔ q i 2 ∈ A then 1 else 2)) else 0 := by
  rw [matrix_cut, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,_,_,hs⟩ := hp i
  by_cases a : q i 0 ∈ A <;> by_cases b : q i 1 ∈ A <;>
    by_cases c : q i 2 ∈ A <;> by_cases d : q i 3 ∈ A <;>
    norm_num [payment, maximumRow, blockHits, crosses, incidence, a,b,c,d] <;> linarith

set_option maxHeartbeats 900000 in
theorem sharp_blob_margin :
    (∀ q : Fin 15, 6 ≤ q.val → ∀ j : Fin 3, j ≠ minimumIndex q →
      (33/2048 : ℚ) ≤ cfTable q j - cfTable q (minimumIndex q)) ∧
    cfTable 9 2 - cfTable 9 (minimumIndex 9) = 33/2048 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 60000 in
theorem example_saturation :
    ∀ A : Finset (Fin 6), 0 ∉ A → 2 ≤ A.card → A.card ≤ 4 →
      (cutSum A distanceTable = (if A.card = 3 then 168 else 144) ↔ A = {2,3,4,5}) := by
  decide +kernel

end FalseBridge
