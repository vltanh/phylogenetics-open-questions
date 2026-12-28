module

public import CoupledQuartets.Arrivals
public import CoupledQuartets.Switching
public import CoupledQuartets.Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v} {s : QuartetState v} {a : Label → Slot}

lemma inactive_edge (N : Network v) {j : Slot} (h : (active s a j).card ≤ 1)
    (i : Resolution) : keep N s a j = 1 ∧ hit N s a j i = 0 := by
  have eq : pairCount s a j = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [keep,hit,eq]

lemma pair_matching (p : Pair) (i : Resolution) :
    matching (leaves p) i = if resolution p = i then {p} else ∅ := by
  have eq (t : Pair) : (t.val.1 ∈ leaves p ∧ t.val.2 ∈ leaves p) ↔ t = p := by
    rw [← leaves_subset]
    exact ⟨fun h => leaves_injective (Finset.eq_of_subset_of_card_le h (by rw [leaves_card,leaves_card])),
      by rintro rfl; exact Finset.Subset.rfl⟩
  ext t
  by_cases h : resolution p = i <;> simp [matching,← and_assoc,eq,h] <;> grind

lemma forced_edge (zero : ∀ x j, N.survival x j = 0) {j : Slot}
    (p : Pair) (e : active s a j = leaves p) (i : Resolution) :
    keep N s a j = 0 ∧ hit N s a j i = (if resolution p = i then 1 else 0) := by
  have hc : pairCount s a j = 1 := by rw [pairCount,e,leaves_card];decide
  have hk : keep N s a j = 0 := by simp [keep,hc,zero]
  refine ⟨hk,?_⟩
  unfold hit
  change (if pairCount s a j = 0 then _ else
    _ / _ * ((matching (active s a j) i).card : ℝ)) = _
  rw [e,pair_matching]
  by_cases ht : resolution p = i <;> simp [hc,hk,ht]

lemma singleton_mass (N : Network v) (b : Bool) (hs : (entrants s).card ≤ 1)
    (a : Label → Slot) : allocationMass N b s a = allocationMass N true s a := by
  cases b
  case true => rfl
  obtain ⟨l,hl⟩ := at_latest s
  have unique (i : Label) : s i = latest s ↔ l = i := by
    constructor
    · intro e
      exact Finset.card_le_one.mp hs l (mem_entrants.mpr hl) i (mem_entrants.mpr e)
    · rintro rfl
      exact hl
  unfold allocationMass
  simp only [Bool.false_eq_true,ite_false,ite_true,unique]
  simp

lemma allocation_uniform (h : valid N) (r : Arrivals N s) (b : Bool)
    (kind : b = true ∨ separated N) (hs : 1 < (entrants s).card)
    (ha : allocationMass N b s a ≠ 0) :
    ∃ j, ∀ i, s i = latest s → a i = j := by
  cases b
  · have sep := kind.resolve_left (by decide)
    rw [independent_mass] at ha
    have pos (i : Label) (hi : s i = latest s) :
        0 < N.inheritance (latest s) (a i) := by
      apply lt_of_le_of_ne (h.2.1 _ _)
      intro he
      apply ha
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localWeight,hi,← he])
    obtain ⟨i,hi⟩ := at_latest s
    exact ⟨a i,fun k hk => sep _ (hs.trans_le (r.at_branch hs)) _ _ (pos k hk) (pos i hi)⟩
  · rw [common_alloc] at ha
    by_contra bad
    apply ha
    refine Finset.sum_eq_zero fun j _ => ?_
    apply ite_eq_right
    rintro rfl
    exact bad ⟨j,fun i hi => ite_eq_left hi⟩

lemma forced_value (zero : ∀ x j, N.survival x j = 0)
    (p : Pair) (hp : entrants s = leaves p)
    (i : Resolution) (b : Bool) (j : Slot) (hj : ∀ i, s i = latest s → a i = j) :
    hit N s a 0 i + keep N s a 0 * hit N s a 1 i +
      keep N s a 0 * keep N s a 1 * cf N b (advance N s a) i =
      if resolution p = i then 1 else 0 := by
  have act : active s a j = leaves p := by
    rw [← hp]
    ext k
    simp [active,mem_entrants]
    exact hj k
  have other (l : Slot) (hl : l ≠ j) : (active s a l).card ≤ 1 := by
    suffices active s a l = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨e,hh⟩ := (Finset.mem_filter.mp hk).2
    exact hl (hh.symm.trans (hj k e))
  have eh := forced_edge zero p act i
  rcases (by decide : ∀ x : Slot, x = 0 ∨ x = 1) j with rfl|rfl
  · simp [eh.1,eh.2]
  · have ek := inactive_edge N (other 0 (by decide)) i
    simp [ek.1,ek.2,eh.1,eh.2]

end CoupledQuartets
