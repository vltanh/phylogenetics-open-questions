module

public import EditRadius.Universal

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Proposition 19** (`prop:sample`). Bounded sublist with the same intersection for all words. -/
theorem single_sample {I : Type} (T : I → Word) (b : I → ℕ) (r : ℕ)
    (h : ∀ i, b i ≤ r) (F : Finset I) :
    ∃ S ⊆ F, S.card ≤ sampleBound r ∧ ∀ X, (∀ i ∈ S, lev (T i) X ≤ b i) →
      ∀ i ∈ F, lev (T i) X ≤ b i := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, Subset.rfl, by simp, fun _ ok => ok⟩
  let W := T a
  by_cases near : ∀ i ∈ F, lev W (T i) ≤ 2*r
  case neg =>
    push Not at near
    obtain ⟨i, hi, dist⟩ := near
    refine ⟨{a,i}, insert_subset ha (singleton_subset_iff.mpr hi), ?_, ?_⟩
    · apply (card_insert_le ..).trans
      rw [card_singleton]
      exact Nat.le_add_right _ _
    · intro X ok
      have left : lev W X ≤ r := (ok a (by simp)).trans (h a)
      have right := (ok i (by simp)).trans (h i)
      have tri := lev_triangle W X (T i)
      rw [lev_symm X (T i)] at tri
      omega
  let grid := partitionGrid W (2*r)
  let K := fun i => traceKeys grid 0 (rowScript W (T i))
  let p := fun i => (b i, profile grid (2*r) W none (rowScript W (T i)))
  let P := range (r+1) ×ˢ codes (Shape (2*r)) (2*r)
  have len (i : I) (hi : i ∈ F) : (rowScript W (T i)).length ≤ 2*r :=
    (row_script W (T i)).2.2.trans_le (near i hi)
  have keys (i : I) (hi : i ∈ F) : (K i).card ≤ 6*r := by
    apply (key_count ..).trans
    have := len i hi
    omega
  have types (i : I) (hi : i ∈ F) : p i ∈ P := by
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h i)), (codes_iff ..).mpr ?_⟩
    exact (profile_length ..).trans_le (len i hi)
  obtain ⟨S, sub, size, rep⟩ := typed_reps F K p P (6*r) (querySize (2*r)) keys types
  refine ⟨insert a S, insert_subset ha sub, ?_, ?_⟩
  · have cnt := codes_bound (Shape (2*r)) (2*r)
    rw [profile_count] at cnt
    unfold P at size
    rw [card_product, card_range] at size
    have bound := size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt))
    have := card_insert_le a S
    unfold sampleBound
    omega
  · intro X ok i hi
    have hx : lev W X ≤ r := (ok a (mem_insert_self ..)).trans (h a)
    have length := (row_script W X).2.2.trans_le hx
    have small := query_count grid (2*r) (rowScript W X) (by omega)
    obtain ⟨j, hj, same, keep⟩ := rep i hi _ small
    obtain ⟨budget, prof⟩ := Prod.mk.inj same
    have good := ok j (mem_insert_of_mem hj)
    exact (sample_transfer (near j (sub hj)) hx (good.trans (h j)) prof keep).trans
      (good.trans_eq budget)

end EditRadius
