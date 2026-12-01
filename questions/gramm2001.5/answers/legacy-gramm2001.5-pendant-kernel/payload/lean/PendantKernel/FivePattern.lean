module
public import PendantKernel.FiveTaxa
@[expose] public section
namespace PendantKernel

def FivePattern (Q : Table) (r : Nat) : Prop :=
  Q {0,1,2,3} = {0,1} ∧ Q {0,1,2,r} = {0,r} ∧ Q {0,1,3,r} = {0,r} ∧
    Q {0,2,3,r} = {2,r} ∧ Q {1,2,3,r} = {1,r}

def sharpMassAt (r m i : Nat) : Nat := if i = r then m else 1

theorem pattern_wellFormed (Q : Table) (r : Nat) (hr : 4 ≤ r) (pattern : FivePattern Q r) :
    wellFormed (fiveTaxa r) Q := by
  intro q hq
  rw [fiveQuartets_eq r hr] at hq
  simp only [fiveQuartets,Finset.mem_insert,Finset.mem_singleton] at hq
  have r0 : r ≠ 0 := by omega
  have r1 : r ≠ 1 := by omega
  have r2 : r ≠ 2 := by omega
  have r3 : r ≠ 3 := by omega
  rcases pattern with ⟨p0,p1,p2,p3,p4⟩
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals simp [p0,p1,p2,p3,p4,Finset.insert_subset_iff,Finset.singleton_subset_iff,
    r0,r1,r2,r3,Ne.symm r0,Ne.symm r1,Ne.symm r2,Ne.symm r3]

theorem collapse_pattern (Q : Table) (r : Nat) (hr : 4 ≤ r) (pattern : FivePattern Q r)
    (q : Finset Nat) (hq : q ∈ (fiveTaxa r).powersetCard 4) :
    (Q q).image (collapseLast r) = sharpFiveTable (q.image (collapseLast r)) := by
  have f0 : collapseLast r 0 = 0 := by simp [collapseLast]; omega
  have f1 : collapseLast r 1 = 1 := by simp [collapseLast]; omega
  have f2 : collapseLast r 2 = 2 := by simp [collapseLast]; omega
  have f3 : collapseLast r 3 = 3 := by simp [collapseLast]; omega
  have fr : collapseLast r r = 4 := by simp [collapseLast]
  have ref0 : sharpFiveTable {0,1,2,3} = {0,1} := by decide +kernel
  have ref1 : sharpFiveTable {0,1,2,4} = {0,4} := by decide +kernel
  have ref2 : sharpFiveTable {0,1,3,4} = {0,4} := by decide +kernel
  have ref3 : sharpFiveTable {0,2,3,4} = {2,4} := by decide +kernel
  have ref4 : sharpFiveTable {1,2,3,4} = {1,4} := by decide +kernel
  rcases pattern with ⟨p0,p1,p2,p3,p4⟩
  rw [fiveQuartets_eq r hr] at hq
  simp only [fiveQuartets,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals simp only [p0,p1,p2,p3,p4,Finset.image_insert,Finset.image_singleton,
    f0,f1,f2,f3,fr,ref0,ref1,ref2,ref3,ref4]

theorem collapse_mass (r m i : Nat) (hr : 4 ≤ r) (hi : i ∈ fiveTaxa r) :
    sharpMass m (collapseLast r i) = sharpMassAt r m i := by
  by_cases h : i = r
  · subst i; simp [sharpMass,sharpMassAt,collapseLast]
  · have small : i < 4 := by simpa [fiveTaxa,h] using hi
    have ne4 : i ≠ 4 := by omega
    simp [sharpMass,sharpMassAt,collapseLast,h,ne4]

theorem collapse_score (Q : Table) (r m : Nat) (hr : 4 ≤ r) (pattern : FivePattern Q r)
    (U : Tree) (validU : valid (fiveTaxa r) U) :
    score (Finset.range 5) sharpFiveTable (relabel (collapseLast r) U) (sharpMass m) =
      score (fiveTaxa r) Q U (sharpMassAt r m) := by
  classical
  let f := collapseLast r
  have inj := collapse_inj r hr
  calc
    _ = ∑ S ∈ ((fiveTaxa r).image f).powersetCard 4,
        if apart (relabel f U) S (sharpFiveTable S) then 0 else ∏ i ∈ S,sharpMass m i := by
      rw [collapse_image r hr]; rfl
    _ = ∑ q ∈ (fiveTaxa r).powersetCard 4,
        if apart (relabel f U) (q.image f) (sharpFiveTable (q.image f)) then 0
          else ∏ i ∈ q.image f,sharpMass m i := (sum_image_quartets (fiveTaxa r) f inj _).symm
    _ = _ := by
      unfold score
      apply Finset.sum_congr rfl
      intro q hq
      have qsub := (Finset.mem_powersetCard.mp hq).1
      rw [← collapse_pattern Q r hr pattern q hq,
        apart_relabel (fiveTaxa r) U f inj (by rw [validU.2]) q (Q q) qsub
          (pattern_wellFormed Q r hr pattern q hq).1]
      have coeff : (∏ i ∈ q.image f,sharpMass m i) = ∏ i ∈ q,sharpMassAt r m i := by
        rw [Finset.prod_image (fun x hx y hy hxy => inj (qsub hx) (qsub hy) hxy)]
        apply Finset.prod_congr rfl
        intro i hi
        exact collapse_mass r m i hr (qsub hi)
      rw [coeff]

def firstSharpAt (r : Nat) : Tree :=
  .fork (.tip 0) (.fork (.fork (.tip 1) (.fork (.tip 2) (.tip 3))) (.tip r))

theorem firstSharpAt_valid (r : Nat) (hr : 4 ≤ r) : valid (fiveTaxa r) (firstSharpAt r) := by
  have r0 : r ≠ 0 := by omega
  have r1 : r ≠ 1 := by omega
  have r2 : r ≠ 2 := by omega
  have r3 : r ≠ 3 := by omega
  constructor
  · simp [firstSharpAt,leaves,Ne.symm r0,Ne.symm r1,Ne.symm r2,Ne.symm r3]
  · have small : Finset.range 4 = ({0,1,2,3} : Finset Nat) := by decide +kernel
    ext x
    simp [firstSharpAt,leaves,fiveTaxa,small,or_comm,or_left_comm,or_assoc]

theorem firstSharpAt_collapse (r : Nat) (hr : 4 ≤ r) :
    relabel (collapseLast r) (firstSharpAt r) = firstSharpTree := by
  have r0 : 0 ≠ r := by omega
  have r1 : 1 ≠ r := by omega
  have r2 : 2 ≠ r := by omega
  have r3 : 3 ≠ r := by omega
  simp [relabel,collapseLast,firstSharpAt,firstSharpTree,r0,r1,r2,r3]

theorem sharpAt_optimum (Q : Table) (r m : Nat) (hr : 4 ≤ r) (pattern : FivePattern Q r) :
    optimum (fiveTaxa r) Q (sharpMassAt r m) = m := by
  apply Nat.le_antisymm
  · have cost := collapse_score Q r m hr pattern (firstSharpAt r) (firstSharpAt_valid r hr)
    rw [firstSharpAt_collapse r hr,firstSharpTree_score] at cost
    have h := optimum_le_score (fiveTaxa r) Q (sharpMassAt r m) (firstSharpAt r) (firstSharpAt_valid r hr)
    rwa [← cost] at h
  · apply le_optimum (fiveTaxa r) Q (sharpMassAt r m) (by simp [fiveTaxa]) m
    intro U validU
    have hv := relabel_valid (fiveTaxa r) U validU (collapseLast r) (collapse_inj r hr)
    rw [collapse_image r hr] at hv
    have h := sharpFive_lower m (relabel (collapseLast r) U) hv
    rwa [collapse_score Q r m hr pattern U validU] at h

end PendantKernel
