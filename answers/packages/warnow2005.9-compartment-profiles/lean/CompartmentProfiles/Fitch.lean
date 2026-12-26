module
public import CompartmentProfiles.FitchDefs

@[expose] public noncomputable section

open CompartmentProfiles CompartmentProfiles.Tree

namespace CompartmentProfilesProof

theorem merge_cost (s t : FitchSummary) (p : Bool) :
    maskCost (combineRoots s t) p =
      min (maskCost s false + maskCost t false + unitChange p false)
          (maskCost s true + maskCost t true + unitChange p true) := by
  obtain ⟨m,a⟩ := s
  obtain ⟨n,b⟩ := t
  cases m <;> cases n <;> cases p <;>
    simp [combineRoots, mergeMask, maskCost, unitChange] <;> omega

/-- `fold` The permitted states and offset encode the entire binary message. -/
theorem fitch_message {X : Type} (col : X → Bool) (t : CompartmentProfiles.Tree X) (p : Bool) :
    maskCost (fitchFold (binaryTip ∘ col) t) p = unitMessage col t p := by
  induction t generalizing p with
  | leaf x =>
    cases p <;> cases h : col x <;>
      simp [fitchFold, binaryTip, maskCost, unitMessage, unitChange, h]
  | fork l r hl hr =>
    rw [fitchFold, merge_cost, unitMessage, hl, hl, hr, hr]

theorem fold_graft {X I : Type} (groups : I → CompartmentProfiles.Tree X) (t : CompartmentProfiles.Tree I) (f : X → FitchSummary) :
    fitchFold f (graft groups t) = fitchFold (fun i => fitchFold f (groups i)) t := by
  induction t with
  | leaf i => rfl
  | fork l r hl hr => rw [graft, fitchFold, hl, hr, fitchFold]

/-- `fold` Reusing group summaries preserves the total score on every binary backbone. -/
theorem backbone_score {X I J : Type} [Fintype J] (cols : J → X → Bool)
    (groups : I → CompartmentProfiles.Tree X) (t : CompartmentProfiles.Tree I) :
    (∑ j, treeScore (cols j) (graft groups t)) =
      ∑ j, (fitchFold (fun i => fitchFold (binaryTip ∘ cols j) (groups i)) t).2 := by
  apply Finset.sum_congr rfl
  intro j _
  rw [treeScore, ← fitch_message, ← fitch_message, fold_graft]
  generalize fitchFold _ t = s
  obtain ⟨m,v⟩ := s
  cases m <;> simp [maskCost]

end CompartmentProfilesProof
