module

public import CalibratedGap.ScoreDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

lemma atMinimum {U : Type} (C : Finset U) (h : C.Nonempty) (v : Score U) :
    ∃ s ∈ C, minimum C h v = v s := by
  obtain ⟨s,hs,e⟩ := mem_image.mp (min'_mem (C.image v) (h.image v))
  exact ⟨s,hs,e.symm⟩

lemma lowerMinimum {U : Type} (C : Finset U) (h : C.Nonempty) (v : Score U) (i : U) (hi : i ∈ C) :
    minimum C h v ≤ v i :=
  min'_le _ _ (mem_image.mpr ⟨i,hi,rfl⟩)

lemma shiftedMinimum {U : Type} (s : U) (C : Finset U) (h : C.Nonempty) (v : Score U) :
    minimum C h (relative s v) = minimum C h v - v s := by
  obtain ⟨i,hi,ei⟩ := atMinimum C h v
  obtain ⟨j,hj,ej⟩ := atMinimum C h (relative s v)
  have f := lowerMinimum _ h v j hj
  have g := lowerMinimum _ h (relative s v) i hi
  unfold relative at *
  omega

/-- `thm:hist` Subtracting the reference score everywhere preserves the paired gap. -/
theorem reference_shift {U : Type} [Fintype U] (s : U) (C : Finset U)
    (hC : C.Nonempty) (v : Score U) :
    gap C hC (relative s v) = gap C hC v := by
  unfold gap
  rw [shiftedMinimum, shiftedMinimum]
  ring

/-- `thm:hist` Restricting an exact minimization cannot improve its value. -/
theorem nonnegativeGap {U : Type} [Fintype U] (C : Finset U) (h : C.Nonempty) (v : Score U) :
    0 ≤ gap C h v := by
  obtain ⟨i,_,hi⟩ := atMinimum C h v
  unfold gap
  rw [hi]
  exact sub_nonneg.mpr (lowerMinimum _ _ _ _ (mem_univ i))

/-- `thm:hist` Integer convolution counts each occurrence in the bank. -/
theorem histogram_convolution {U : Type} [Fintype U] [DecidableEq U]
    (previous step : List (Score U)) (z : Score U) :
    histogram (previous.flatMap fun v => step.map fun w => v + w) z =
      ∑ w ∈ step.toFinset, histogram step w * histogram previous (z - w) := by
  unfold histogram
  induction previous with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    simp only [List.count_cons, beq_iff_eq, mul_add, sum_add_distrib]
    rw [add_comm]
    congr 1
    have e : (step.map (fun w => v+w)).count z = step.count (z-v) := by
      have f := List.count_map_of_injective step (fun w => v+w)
        (by intro i j h; exact add_left_cancel h) (z-v)
      simpa using f
    rw [e]
    have iff (w : Score U) : v = z - w ↔ w = z - v := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm]
    simp only [iff, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (z-v)]
    · simp
    · intro i _ h
      simp [h]
    · intro h
      have hh : z-v ∉ step := by simpa using h
      simp [List.count_eq_zero_of_not_mem hh]

/-- `thm:hist` The product of bank sizes counts the full list of score vectors. -/
theorem tableSize {U : Type} (banks : List (List (Score U))) :
    (totalRows banks).length = (banks.map List.length).prod := by
  induction banks with
  | nil => simp [totalRows]
  | cons b bs ih =>
    simp [totalRows, List.length_flatMap, ih, mul_comm]

/-- `thm:hist` Aggregating equal terminal vectors counts exactly the paired draw event. -/
theorem tableWeight {U : Type} [Fintype U] [DecidableEq U] (banks : List (List (Score U)))
    (C : Finset U) (h : C.Nonempty) (d : ℤ) :
    weightAt banks C h d = ((totalRows banks).map (gap C h)).count d := by
  unfold weightAt histogram
  generalize totalRows banks = l
  have e (s : Finset (Score U)) (hs : ∀ z ∈ l, z ∈ s) :
      (∑ z ∈ s, if gap C h z = d then l.count z else 0) =
        (l.map (gap C h)).count d := by
    induction l with
    | nil => simp
    | cons v vs ih =>
      have hv := hs v List.mem_cons_self
      have rest (z) (hz : z ∈ vs) := hs z (List.mem_cons_of_mem _ hz)
      have plus (p : Prop) [Decidable p] (x y : ℕ) : (if p then x+y else 0) =
          (if p then x else 0) + (if p then y else 0) := by split <;> simp
      simp only [List.map_cons, List.count_cons, beq_iff_eq, plus,
        sum_add_distrib]
      rw [ih rest]
      congr 1
      rw [sum_eq_single_of_mem v hv]
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
  exact e _ fun _ h => List.mem_toFinset.mpr h

end CalibratedGap
