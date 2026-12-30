module

public import FoldingGap.Defs

@[expose] public section

namespace FoldingGap

lemma triple_count_base (k : ℕ) (i : Bool) (s : Fin 3) :
    (leaves (triple (k:=k) i)).count (Sum.inl s) = 1 := by
  cases i <;> fin_cases s <;> simp [triple,leaves,aTaxon,bTaxon,cTaxon]

lemma triple_count_extra (k : ℕ) (i : Bool) (s : Fin k) :
    (leaves (triple (k:=k) i)).count (Sum.inr s) = 0 := by
  cases i <;> simp [triple,leaves,aTaxon,bTaxon,cTaxon]

lemma pad_count_base (k : ℕ) (i : Bool) (s : Fin 3) (j : ℕ) :
    (leaves (pad (triple (k:=k) i) j)).count (Sum.inl s) = 1 := by
  by_cases hj : j < k
  · rw [pad,dite_eq_left hj]
    simpa [leaves] using pad_count_base k i s (j+1)
  · rw [pad,dite_eq_right hj]
    exact triple_count_base k i s
termination_by k-j
decreasing_by omega

lemma pad_count_extra (k : ℕ) (i : Bool) (s : Fin k) (j : ℕ) :
    (leaves (pad (triple (k:=k) i) j)).count (Sum.inr s) =
      if j ≤ s.val then 1 else 0 := by
  by_cases hj : j < k
  · rw [pad,dite_eq_left hj]
    simp only [leaves,List.count_append]
    rw [pad_count_extra k i s (j+1)]
    simp only [List.count_singleton]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · rw [pad,dite_eq_right hj,triple_count_extra]
    have hs : ¬ j ≤ s.val := by have := s.isLt; omega
    simp [hs]
termination_by k-j
decreasing_by omega

theorem copy_count (k : ℕ) (i : Bool) (s : Species k) :
    (leaves (copyTree k i)).count s = 1 := by
  cases s with
  | inl s => exact pad_count_base k i s 0
  | inr s => simpa [copyTree] using pad_count_extra k i s 0

theorem exactly_two_copies (k : ℕ) (s : Species k) :
    (leaves (copyTree k false) ++ leaves (copyTree k true)).count s = 2 := by
  simp [List.count_append,copy_count]

lemma pad_keeps_base (k : ℕ) (i : Bool) (j : ℕ) :
    aTaxon ∈ leaves (pad (triple (k:=k) i) j) := by
  by_cases hj : j < k
  · rw [pad,dite_eq_left hj]
    exact List.mem_append_right _ (pad_keeps_base k i (j+1))
  · rw [pad,dite_eq_right hj]
    cases i <;> simp [triple,leaves]
termination_by k-j
decreasing_by omega

lemma triple_well_behaved (k : ℕ) (i : Bool) : WellBehaved (triple (k:=k) i) := by
  cases i <;> simp [triple, WellBehaved, leaves, aTaxon, bTaxon, cTaxon] <;>
    intro same <;>
    have contradiction := congrArg (fun t : Finset (Species k) => aTaxon ∈ t) same <;>
    simp [aTaxon] at contradiction

lemma pad_well_behaved (k : ℕ) (i : Bool) (j : ℕ) :
    WellBehaved (pad (triple (k:=k) i) j) := by
  by_cases hj : j < k
  · rw [pad,dite_eq_left hj]
    refine ⟨?_,trivial,pad_well_behaved k i (j+1)⟩
    intro heq
    have ha : aTaxon ∈ (leaves (pad (triple (k:=k) i) (j+1))).toFinset := by
      simpa using pad_keeps_base k i (j+1)
    rw [← heq] at ha
    simp [leaves,aTaxon] at ha
  · rw [pad,dite_eq_right hj]
    exact triple_well_behaved k i
termination_by k-j
decreasing_by omega

theorem input_well_behaved (k : ℕ) :
    WellBehaved (copyTree k false) ∧ WellBehaved (copyTree k true) :=
  ⟨pad_well_behaved k false 0,pad_well_behaved k true 0⟩

end FoldingGap
