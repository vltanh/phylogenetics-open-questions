module

public import SelectiveQuartets.Defs

@[expose] public noncomputable section

open SelectiveQuartets Finset
open scoped Classical

namespace SelectiveQuartetsProof

theorem selection_window (x : Fin 3 → ℕ) (g j k : Fin 3)
    (hgj : g ≠ j) (hgk : g ≠ k) (hjk : j ≠ k) :
    selects x g ↔ x j + priority j g ≤ x g ∧ x k + priority k g ≤ x g := by
  constructor
  · exact fun h => ⟨h j, h k⟩
  rintro ⟨hj, hk⟩ i
  have hi : i = g ∨ i = j ∨ i = k := by omega
  rcases hi with rfl | rfl | rfl
  · simp [priority]
  · exact hj
  · exact hk

theorem discrete_conditional_calibration {A : Type*} [Fintype A]
    (ν : A → ℝ) (stat : A → ℝ) (retained : Finset A) (α : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hmass : 0 < ∑ x ∈ retained, ν x) (hα : 0 ≤ α) :
    (∑ x ∈ retained.filter (fun z => fairTail ν stat retained z ≤ α), ν x) ≤
      α * (∑ x ∈ retained, ν x) := by
  let S := retained.filter (fun z => fairTail ν stat retained z ≤ α)
  by_cases hh : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := S.exists_min_image stat hh
    refine le_trans (b := ∑ z ∈ retained.filter (fun y => stat x ≤ stat y), ν z) ?_
      ((div_le_iff₀ hmass).mp (mem_filter.mp hx).2)
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun z _ _ => hν z)
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, hmin y hy⟩
  change ∑ x ∈ S, ν x ≤ _
  rw [not_nonempty_iff_eq_empty.mp hh, sum_empty]
  exact mul_nonneg hα hmass.le

theorem score_slice_iff {d : ℕ} (margin slope : Fin d → ℝ) (seen proposed : ℝ) :
    scoreSlice margin slope seen proposed ↔ scoreBounds margin slope seen proposed := by
  unfold scoreSlice scoreBounds
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [sub_le_comm, le_div_iff₀ hj]
      linarith [h j]
    · rw [le_sub_comm, div_le_iff_of_neg hj]
      linarith [h j]
    · simpa [hj] using h j
  rintro ⟨hp, hn, hz⟩ j
  rcases lt_trichotomy (slope j) 0 with hs | hs | hs
  · have h := hn j hs
    rw [le_sub_comm, div_le_iff_of_neg hs] at h
    linarith
  · simpa [hs] using hz j hs
  · have h := hp j hs
    rw [sub_le_comm, le_div_iff₀ hs] at h
    linarith

theorem weighted_simultaneous {J Ω : Type*} [Fintype J] [Fintype Ω]
    (μ : Ω → ℝ) (nulls : Finset J) (p : J → Ω → ℝ) (w : J → ℝ) (α : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hα : 0 ≤ α) (hw : ∀ j, 0 ≤ w j)
    (hwSum : ∑ j ∈ nulls, w j ≤ 1)
    (hp : ∀ j ∈ nulls,
      (∑ x ∈ Finset.univ.filter (fun x => p j x ≤ α * w j), μ x) ≤ α * w j) :
    (∑ x ∈ Finset.univ.filter (fun x => ∃ j ∈ nulls, p j x ≤ α * w j), μ x) ≤ α := by
  have hbudget := sum_nonneg (s := nulls) (fun j _ => hw j)
  refine le_trans (b := ∑ j ∈ nulls, ∑ x ∈ univ.filter (fun x => p j x ≤ α * w j), μ x) ?_ ?_
  · simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_le_sum (fun x _ => ?_)
    have hnonneg (j : J) (_ : j ∈ nulls) :
        0 ≤ if p j x ≤ α * w j then μ x else 0 := by split <;> simp [hμ]
    split
    · next h =>
      obtain ⟨j, hj, h⟩ := h
      simpa [h] using single_le_sum hnonneg hj
    · exact sum_nonneg hnonneg
  · calc
      _ ≤ ∑ j ∈ nulls, α * w j := sum_le_sum hp
      _ = α * ∑ j ∈ nulls, w j := (mul_sum ..).symm
      _ ≤ α := by simpa using mul_le_mul le_rfl hwSum hbudget hα

lemma ordered_cross (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (x y p : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 / 3 ≤ p) (hmax : p ≤ 1) :
    orderedMass n a p x * orderedMass n b (1 / 3) y ≤
    orderedMass n a (1 / 3) x * orderedMass n b p y := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ 1 - p := by linarith
  let c : ℝ := (n.choose a : ℝ) * (n.choose b : ℝ) * x * y *
    p ^ a * (1 / 3 : ℝ) ^ a * (1 - p) ^ (n - b) * (1 - 1 / 3 : ℝ) ^ (n - b)
  have ht : 0 ≤ c := by unfold c; positivity
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ (1 / 3 : ℝ) * (1 - p) by positivity)
      (show (1 / 3 : ℝ) * (1 - p) ≤ p * (1 - 1 / 3) by linarith) (b - a)) ht
  unfold orderedMass
  have h1 (q : ℝ) : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  have h2 (q : ℝ) : q ^ (n - a) = q ^ (n - b) * q ^ (b - a) := by
    rw [← pow_add, show n - b + (b - a) = n - a by omega]
  rw [h1, h1 p, h2, h2 (1 - 1 / 3)]
  unfold c at h
  rw [mul_pow, mul_pow p] at h
  convert h using 1 <;> ring

theorem selected_order_monotone (n : ℕ) (w : ℕ → ℝ) (p : ℝ) (t : ℕ)
    (hw : ∀ r, 0 ≤ w r) (hp : 1 / 3 ≤ p) (hmax : p ≤ 1)
    (hbase : 0 < ∑ r ∈ Finset.range (n + 1), orderedMass n r (1 / 3) (w r))
    (hactual : 0 < ∑ r ∈ Finset.range (n + 1), orderedMass n r p (w r)) :
    (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ t), orderedMass n r p (w r)) /
      (∑ r ∈ Finset.range (n + 1), orderedMass n r p (w r)) ≤
    (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ t),
        orderedMass n r (1 / 3) (w r)) /
      (∑ r ∈ Finset.range (n + 1), orderedMass n r (1 / 3) (w r)) := by
  rw [div_le_div_iff₀ hactual hbase]
  let S := range (n + 1)
  let A := S.filter (· ≤ t)
  let f := fun r => orderedMass n r p (w r)
  let g := fun r => orderedMass n r (1 / 3) (w r)
  change (∑ r ∈ A, f r) * (∑ r ∈ S, g r) ≤ (∑ r ∈ A, g r) * (∑ r ∈ S, f r)
  rw [← sum_filter_add_sum_filter_not S (· ≤ t) g,
    ← sum_filter_add_sum_filter_not S (· ≤ t) f, mul_add, mul_add]
  apply add_le_add (mul_comm _ _).le
  rw [sum_mul_sum, sum_mul_sum]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  exact ordered_cross n a b ((mem_filter.mp ha).2.trans (le_of_not_ge (mem_filter.mp hb).2))
    (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)) _ _ _ (hw a) (hw b) hp hmax

end SelectiveQuartetsProof
