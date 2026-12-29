module

public import CoupledQuartets.Schedule
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v} {s : QuartetState v}

def sameSlot (s : QuartetState v) (j : Slot) (i : Label) : Slot :=
  if s i = latest s then j else 0

def assigns (s : QuartetState v) (a : Label → Slot) : Prop :=
  ∀ i, s i ≠ latest s → a i = 0

lemma sameSlot_assigns (s : QuartetState v) (j : Slot) : assigns s (sameSlot s j) := by
  intro i h
  exact ite_eq_right h

lemma sameSlot_match {a : Label → Slot} (h : assigns s a) (j : Slot) :
    (∀ i, s i = latest s → a i = j) ↔ a = sameSlot s j := by
  constructor
  · intro r
    funext i
    unfold sameSlot
    split
    · exact r i (by assumption)
    · exact h i (by assumption)
  · rintro rfl i hi
    exact ite_eq_left hi

lemma common_alloc (N : Network v) (s : QuartetState v) (a : Label → Slot) :
    allocationMass N true s a =
      ∑ j, if a = sameSlot s j then N.inheritance (latest s) j else 0 := by
  classical
  unfold allocationMass
  by_cases h : assigns s a <;> unfold assigns at h
  · rw [ite_eq_left h,ite_eq_left rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sameSlot_match h j]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro rfl
    exact h (sameSlot_assigns s j)

lemma common_average (N : Network v) (s : QuartetState v) (f : (Label → Slot) → ℝ) :
    ∑ a, allocationMass N true s a * f a =
      ∑ j, N.inheritance (latest s) j * f (sameSlot s j) := by
  simp only [common_alloc,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_ite_eq' _ _

def localWeight (N : Network v) (s : QuartetState v) (i : Label) (j : Slot) : ℝ :=
  if s i = latest s then N.inheritance (latest s) j else if j = 0 then 1 else 0

lemma independent_mass (N : Network v) (s : QuartetState v) (a : Label → Slot) :
    allocationMass N false s a = ∏ i, localWeight N s i (a i) := by
  classical
  unfold allocationMass
  by_cases ha : assigns s a <;> unfold assigns at ha
  · rw [ite_eq_left ha,ite_eq_right (by decide : (false = true) → False)]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : s i = latest s
    · simp [hi,localWeight]
    · simp [hi,localWeight,ha i hi]
  · rw [ite_eq_right ha]
    obtain ⟨i,h⟩ := not_forall.mp ha
    obtain ⟨hi,he⟩ := not_imp.mp h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localWeight,hi,he])

lemma allocation_nonneg (h : valid N) (b : Bool) (s : QuartetState v) (a : Label → Slot) :
    0 ≤ allocationMass N b s a := by
  cases b
  · rw [independent_mass]
    refine Finset.prod_nonneg fun i _ => ?_
    unfold localWeight
    split
    · exact h.2.1 _ _
    · split
      · exact zero_le_one
      · exact le_rfl
  · rw [common_alloc]
    exact Finset.sum_nonneg fun j _ => by split; exact h.2.1 _ _;exact le_rfl

lemma allocation_total (h : valid N) (b : Bool) (s : QuartetState v) :
    ∑ a, allocationMass N b s a = 1 := by
  cases b
  · simp only [independent_mass]
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : s i = latest s
    · simpa [localWeight,hi] using h.2.2 (latest s)
    · simp [localWeight,hi]
  · simpa [h.2.2] using common_average N s (fun _ => 1)


end CoupledQuartets
