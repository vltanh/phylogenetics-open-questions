module

public import BoundaryTrees.FiveLaws

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {D : Law}

lemma sun_spectrum : sunData.f = kim (1/4) 1 := by
  funext h
  rw [CycleData.f,CycleData.seg,prod_eq_single_of_mem sun.edge (mem_univ _)]
  · simp [sunData]
  intro i _ n
  simp [sunData,n,identity]

lemma sun_local : localCriterion sunData.f sunData.A sunData.B := by
  rw [sun_spectrum]
  right
  refine ⟨(0,1),(1,0),(1,1),by decide,by decide,by decide,by decide,by decide,by decide,
    ?_,?_,?_,?_⟩ <;> norm_num [kim,sunData,CycleData.A,CycleData.B,half]

lemma sun_connectors : sunData.L = kim (1/2) 1 ∧ sunData.R = kim (1/2) 1 ∧
    sunData.Z = kim (5/8) (1/2) := by
  have u : positiveNormalized (kim (1/2) 1) := kim_pos (by norm_num) (by norm_num)
  have j : positiveNormalized (kim (5/8) (1/2)) := kim_pos (by norm_num) (by norm_num)
  have k : Pairs sunData.f sunData.A sunData.B (kim (1/2) 1) (kim (1/2) 1) (kim (5/8) (1/2)) := by
    rw [sun_spectrum]
    refine ⟨u,u,j,fun h => ?_,fun h => ?_,fun h => ?_⟩
    all_goals
      by_cases n : h = 0
      · norm_num [n,kim,sunData,leftPair,rightPair,CycleData.A,CycleData.B,half]
      by_cases m : h = (0,1)
      · norm_num [m,kim,sunData,leftPair,rightPair,CycleData.A,CycleData.B,half]
      norm_num [n,m,kim,sunData,leftPair,rightPair,CycleData.A,CycleData.B,half]
  exact ⟨k.unique.1.symm,k.unique.2.1.symm,k.unique.2.2.symm⟩

lemma sun_active (z : D.strict = false) (m : D.model ≠ .JC) : sunData.active D := by
  refine ⟨by norm_num [sunData],by norm_num [sunData],half_ok D,half_ok D,fun i => ?_⟩
  change D.accepts (if i = sun.edge then kim (1/4) 1 else identity)
  split
  · exact kim_ok z m (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Law.accept_id z

lemma sun_reduced : sunData.reduced sun.edge :=
  ⟨sun_local,fun i n => by simp [sunData,n]⟩

end
end BoundaryTrees
