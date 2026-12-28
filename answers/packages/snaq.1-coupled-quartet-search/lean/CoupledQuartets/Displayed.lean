module

public import CoupledQuartets.Coalescing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v} {s : QuartetState v}

lemma cf_singleton (N : Network v) (s : QuartetState v) (b : Bool) (i : Resolution)
    (hz : (latest s).val ≠ 0) (hs : (entrants s).card ≤ 1) :
    cf N b s i = ∑ j, N.inheritance (latest s) j * cf N b (advance N s (sameSlot s j)) i := by
  rw [cf_recursion,ite_eq_right hz,← common_average N s (fun a => cf N b (advance N s a) i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have lo (j : Slot) : (active s a j).card ≤ 1 := by
    exact (Finset.card_le_card (show active s a j ⊆ entrants s from
      fun _ hx => mem_entrants.mpr (Finset.mem_filter.mp hx).2.1)).trans hs
  have h0 := inactive_edge N (lo 0) i
  have h1 := inactive_edge N (lo 1) i
  simp [h0.1,h0.2,h1.1,h1.2,singleton_mass N b hs]

lemma cf_meeting (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (r : Arrivals N s) (b : Bool) (kind : b = true ∨ separated N) (i : Resolution)
    (hz : (latest s).val ≠ 0) (hs : (entrants s).card = 2) :
    cf N b s i = switchLaw N s i := by
  obtain ⟨k,l,ne,e⟩ := Finset.card_eq_two.mp hs
  obtain ⟨p,hp⟩ : ∃ p : Pair, entrants s = leaves p := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨⟨(k,l),lt⟩,e⟩
    · exact ⟨⟨(l,k),gt⟩,e.trans (Finset.pair_comm _ _)⟩
  rw [cf_recursion,ite_eq_right hz,switch_pair h p hp]
  nth_rw 1 [← one_mul (if resolution p = i then (1:ℝ) else 0)]
  rw [← allocation_total h b s,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : allocationMass N b s a = 0
  · simp [ha]
  obtain ⟨j,hj⟩ := allocation_uniform h r b kind (by omega) ha
  rw [forced_value zero p hp i b j hj,allocation_total h b s]

lemma switch_recovers (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (binary : ∀ x, (possibleChildren N x).card ≤ 2)
    (r : Arrivals N s) (b : Bool) (kind : b = true ∨ separated N) (i : Resolution) :
    cf N b s i = switchLaw N s i := by
  suffices ∀ k : ℕ, ∀ t : QuartetState v, (latest t).val < k → Arrivals N t →
      cf N b t i = switchLaw N t i from this v s (latest s).isLt r
  intro k
  induction k with
  | zero => intro t ht;exact (Nat.not_lt_zero _ ht).elim
  | succ k ih =>
    intro t ht u
    have hz := arrivals_nonroot u binary
    have bd := arrivals_bound u binary
    by_cases lone : (entrants t).card ≤ 1
    · rw [cf_singleton N t b i hz lone,switch_single h hz lone]
      apply Finset.sum_congr rfl
      intro j _
      rcases (h.2.1 (latest t) j).eq_or_lt with e|pos
      · rw [← e,zero_mul,zero_mul]
      · have lt := Fin.lt_def.mp (latest_decreases N t (sameSlot t j) hz)
        rw [ih _ (by omega) (u.next lone hz j pos)]
    · exact cf_meeting h zero u b kind i hz (by omega)

theorem zero_survival_displayed_law {v : ℕ} (N : Network v)
    (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (binary : ∀ x, (possibleChildren N x).card ≤ 2)
    (s : QuartetState v) (distinct : Function.Injective s)
    (leaf : ∀ i, possibleChildren N (s i) = ∅) (i : Resolution) :
    cf N true s i = switchLaw N s i :=
  switch_recovers h zero binary (sampled N s distinct leaf) true (.inl rfl) i

theorem independent_displayed_law {v : ℕ} (N : Network v)
    (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (binary : ∀ x, (possibleChildren N x).card ≤ 2) (split : separated N)
    (s : QuartetState v) (distinct : Function.Injective s)
    (leaf : ∀ i, possibleChildren N (s i) = ∅) (i : Resolution) :
    cf N false s i = switchLaw N s i :=
  switch_recovers h zero binary (sampled N s distinct leaf) false (.inr split) i

end CoupledQuartets
