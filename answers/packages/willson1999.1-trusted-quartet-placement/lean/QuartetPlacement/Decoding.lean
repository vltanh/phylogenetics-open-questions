module
public import QuartetPlacement.Adaptive
public section
namespace QuartetPlacement

theorem hamming_symm {m : ℕ} (a b : Fin m → Option Bool) : hamming a b = hamming b a := by
  simp [hamming,ne_comm]

theorem hamming_triangle {m : ℕ} (a b c : Fin m → Option Bool) :
    hamming a c ≤ hamming a b + hamming b c := by
  unfold hamming
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at *
  by_contra! both
  exact h (both.1.trans both.2)

/-- Theorem 4. Weighted site separation is the actual Hamming distance between
the two ternary transcript words for the submitted queries. -/
theorem batch_distance {m : ℕ} (T : Tree) (queries : Fin m → Addr)
    (ok : ∀ i, queries i ∈ sites T) (e f : Addr) :
    hamming (fun i => reply (queries i) e) (fun i => reply (queries i) f) =
      separation T (fun q => (Finset.univ.filter (fun i => queries i = q)).card) e f := by
  classical
  unfold hamming separation
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  trans ∑ i : Fin m, ∑ q ∈ sites T, if queries i = q ∧ reply q e ≠ reply q f then 1 else 0
  · apply Finset.sum_congr rfl
    intro i _
    by_cases same : reply (queries i) e = reply (queries i) f
    · simp [same,ite_and]
    · simp [same,ok,ite_and]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    by_cases same : reply q e = reply q f <;> simp [same]

/-- Theorem 4. Two radius-t Hamming balls around ternary response words overlap
exactly up through distance 2t. -/
theorem balls_overlap {m : ℕ} (a b : Fin m → Option Bool) (t : ℕ) :
    (∃ w, hamming a w ≤ t ∧ hamming b w ≤ t) ↔ hamming a b ≤ 2*t := by
  constructor
  · rintro ⟨w,ha,hb⟩
    have ht := hamming_triangle a w b
    rw [hamming_symm w b] at ht
    omega
  · intro close
    let D : Finset (Fin m) := Finset.univ.filter (fun i => a i ≠ b i)
    have dd : D.card = hamming a b := rfl
    obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq (s := D) (min_le_right t D.card)
    let w : Fin m → Option Bool := fun i => if i ∈ S then b i else a i
    refine ⟨w,?_,?_⟩
    · unfold hamming
      have eq : Finset.univ.filter (fun i => a i ≠ w i) = S := by
        ext i
        by_cases h : i ∈ S
        · have ne := (Finset.mem_filter.mp (sub h)).2
          simp [w,h,ne]
        · simp [w,h]
      rw [eq,sz]
      exact min_le_left _ _
    · unfold hamming
      have eq : Finset.univ.filter (fun i => b i ≠ w i) = D \ S := by
        ext i
        by_cases h : i ∈ S <;> simp [D,w,h,ne_comm]
      rw [eq,Finset.card_sdiff_of_subset sub,sz]
      omega

end QuartetPlacement
