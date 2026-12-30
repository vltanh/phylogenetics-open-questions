module

public import MultiParent.CoreDefs

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

theorem witness_pendant (p : I → ℝ) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) (d : {i // i ∈ C} → ℝ) (i : {i // i ∈ C}) :
    ((witnessData p M d).basic.rootAnchor i + (witnessData p M d).anchorWitness i i -
      (witnessData p M d).rootWitness i) / 2 = M.pendant i := by
  simp only [witnessData, attachmentData, hd]
  ring

theorem witness_observations (p q : I → ℝ) (M N : AttachmentParameters I)
    (hm : ∀ i, M.cross i i = 0) (hn : ∀ i, N.cross i i = 0)
    (d e : {i // i ∈ C} → ℝ) :
    witnessData p M d = witnessData q N e ↔
      attachmentData p M = attachmentData q N ∧
        (∀ i ∈ C, M.pendant i = N.pendant i) ∧ d = e := by
  constructor
  · intro h
    have hb (i : I) (hi : i ∈ C) : M.pendant i = N.pendant i := by
      have heq := witness_pendant p M hm d ⟨i,hi⟩
      rw [h, witness_pendant q N hn] at heq
      exact heq.symm
    refine ⟨congrArg WitnessData.basic h, hb, ?_⟩
    funext i
    have hz := congrFun (congrFun (congrArg WitnessData.anchorWitness h) i) i
    simp only [witnessData, hm, hn, hb i i.property] at hz
    exact add_left_cancel hz
  · rintro ⟨h,hb,rfl⟩
    have hr := congrArg AttachmentData.rootAnchor h
    have hy := congrArg AttachmentData.hybridAnchor h
    have ha := congrArg AttachmentData.anchorPair h
    refine WitnessData.ext h ?_ ?_ ?_ ?_
    · funext i
      have hi := congrFun hr i
      simp only [attachmentData, hb i i.property] at hi
      exact congrArg (· + d i) (add_right_cancel hi)
    · funext i
      have hi := congrFun hy i
      simp only [attachmentData, hb i i.property] at hi
      simp only [witnessData]
      linarith
    · funext j i
      by_cases hji : j = i.val
      · subst j
        simp [witnessData, hm, hn, hb i i.property]
      · have hi := congrFun (congrFun ha j) i
        simp only [attachmentData, ite_eq_right hji, hb i i.property] at hi
        exact congrArg (· + d i) (add_right_cancel hi)
    · funext i j
      by_cases hij : i = j
      · subst j
        simp [witnessData]
      · have hne : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
        have hi := congrFun (congrFun ha i) j
        simp only [attachmentData, ite_eq_right hne, hb i i.property, hb j j.property] at hi
        simp only [witnessData, ite_eq_right hij]
        linarith

end

end MultiParent
