module

public import ParsimonyMatching.ChangeDefs
public import ParsimonyMatching.Matching

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

lemma pendant_changes (f : Finset (Finset X)) (s : Finset X) :
    ∃ j, changeRealizes f s j ∧ j.card = s.card := by
  let h := fun x : X => ({x} : Finset X)
  have hi : Function.Injective h := by intro x y hxy; simpa [h] using hxy
  refine ⟨s.image h, ⟨(image_mono h (subset_univ s)).trans subset_union_right,
      Or.inl ?_⟩,card_image_of_injective _ hi⟩
  ext x
  simp only [paritySet,mem_filter,mem_univ,true_and,filter_image,card_image_of_injective _ hi]
  simp only [h,mem_singleton]
  have hf : s.filter (x = ·) = if x ∈ s then {x} else ∅ := by
    ext y; by_cases hy : x = y <;> by_cases hx : x ∈ s <;> simp_all [eq_comm]
  rw [hf]; by_cases hx : x ∈ s <;> simp [hx]

lemma length_attained (f : Finset (Finset X)) (s : Finset X) :
    ∃ j, changeRealizes f s j ∧ j.card = binaryLength f s :=
  Nat.sInf_mem (s := {k | ∃ changed, changeRealizes f s changed ∧ changed.card = k})
    ⟨_,pendant_changes f s⟩

lemma length_ub {j : Finset (Finset X)} (h : changeRealizes f s j) :
    binaryLength f s ≤ j.card :=
  Nat.sInf_le (s := {k | ∃ changed, changeRealizes f s changed ∧ changed.card = k})
    ⟨_,h,rfl⟩

lemma singleton_changes (s : Finset X) : paritySet {s} = s := by
  ext x
  by_cases hx : x ∈ s <;> simp [paritySet,hx,Finset.filter_singleton]

lemma length_pos (f : Finset (Finset X)) (hs : nontrivial s) :
    1 ≤ binaryLength f s := by
  obtain ⟨j,⟨_,he⟩,hj⟩ := length_attained f s
  rw [← hj]
  by_contra! h
  have hz := card_eq_zero.mp (show j.card = 0 by omega)
  have hn := ((same_nontriv he).mp hs).1
  simp [hz,paritySet] at hn

/-- `prop:changes` A nontrivial binary character costs one change exactly when displayed. -/
theorem length_one_iff {X : Type} [Fintype X] [DecidableEq X]
    (full : Finset (Finset X)) (s : Finset X) (hs : nontrivial s) :
    binaryLength full s = 1 ↔ displays full s := by
  constructor
  · intro h
    obtain ⟨j,⟨hm,he⟩,hj⟩ := length_attained full s
    obtain ⟨a,rfl⟩ := card_eq_one.mp (hj.trans h)
    rw [singleton_changes] at he
    rcases mem_union.mp (hm (mem_singleton_self _)) with ha|ha
    · exact ⟨_,ha,he⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    have hn := ((same_nontriv he).mp hs).1
    simp at hn
  rintro ⟨t,ht,he⟩
  refine le_antisymm ?_ (length_pos full hs)
  have h : changeRealizes full s {t} :=
    ⟨singleton_subset_iff.mpr (mem_union_left _ ht),by rw [singleton_changes]; exact he⟩
  simpa using length_ub h

/-- `prop:changes` The minimum in the binary change model gives the cherry savings formula. -/
theorem binary_score_eq {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges full : Finset (Finset X))
    (hx : 5 ≤ Fintype.card X) (hedge : ∀ p ∈ edges, p.card = 2) :
    binaryScore weight edges full = doubletonCost weight edges full := by
  classical
  unfold binaryScore doubletonCost cherryWeight weightOf
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hs : nontrivial p := by simp only [nontrivial,card_opposite,hedge _ hp]; omega
  by_cases hd : displays full p
  · simp only [hd,↓reduceIte,(length_one_iff _ _ hs).mpr hd]
    push_cast; ring
  obtain ⟨j,hj,he⟩ := pendant_changes full p
  have h₁ := length_pos full hs
  have h₂ := (length_ub hj).trans_eq (he.trans (hedge _ hp))
  have hn := mt (length_one_iff full p hs).mp hd
  have h : binaryLength full p = 2 := by omega
  simp only [hd,↓reduceIte,h]
  push_cast; ring

end ParsimonyMatchingProof
