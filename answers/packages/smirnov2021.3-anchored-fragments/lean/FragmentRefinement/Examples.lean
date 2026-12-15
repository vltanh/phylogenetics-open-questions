module
public import FragmentRefinement.Feasible

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

theorem anchor_geometry (x b length dL dR : ℝ)
    (hL : dL = x + b) (hR : dR = length - x + b) :
    x = (dL - dR + length) / 2 ∧ b = (dL + dR - length) / 2 := by
  constructor <;> linarith

private lemma sym : SymmetricData onlyPair := by
  intro a b
  unfold onlyPair
  split_ifs <;> grind

private lemma shallow :
    RootSplit (Finset.univ : Finset (Fin 3)) {0, 1} 0 shallowDepth onlyPair := by
  refine ⟨by unfold IsPartitionSide; decide,1/2,
    .fork 2 (.leaf 0 3) (.leaf 1 3),.leaf 2 1,by rfl,by decide,?_⟩
  refine ⟨by decide,?_,?_,?_⟩
  · norm_num [DepthTree.positive,DepthTree.leaves]
  · intro i _
    fin_cases i <;> simp [DepthTree.leafHeight,shallowDepth]
  · intro i _ j _ ne v e
    fin_cases i <;> fin_cases j <;>
      simp [DepthTree.leaves,DepthTree.lcaHeight,onlyPair] at e ⊢ <;> grind

private lemma choices (A : Finset (Fin 3))
    (h : RootSplit Finset.univ A 0 shallowDepth onlyPair) :
    A = {0,1} ∨ A = {2} := by
  obtain ⟨_,r,l,u,_,_,z⟩ := id h
  obtain ⟨p,early|⟨w,⟨⟨i,hi,j,hj,_,e⟩,_⟩,ht,_⟩⟩ :=
    (characterize_root_split _ _ _ _ _ sym ⟨_,z⟩).mp h
  · have eq := early 0 (by simp) 1 (by simp) (by decide) 2 (by simp [onlyPair])
    have : ∀ B : Finset (Fin 3), IsPartitionSide Finset.univ B →
        (0 ∈ B ↔ 1 ∈ B) → B = {0,1} ∨ B = {2} := by unfold IsPartitionSide; decide
    exact this A p eq
  · have bound := ht 2 (by simp)
    norm_num [shallowDepth] at bound
    unfold onlyPair at e
    split at e <;> simp at e
    linarith

theorem shallow_anchor_recovers :
    RootSplit (Finset.univ : Finset (Fin 3)) {0, 1} 0 shallowDepth onlyPair ∧
      UniqueSplit (Finset.univ : Finset (Fin 3)) 0 shallowDepth onlyPair := by
  refine ⟨shallow,?_⟩
  intro A B a b
  rcases choices A a with rfl|rfl <;> rcases choices B b with rfl|rfl <;> decide

theorem deeper_anchor_ambiguous :
    ∃ A B : Finset (Fin 3),
      RootSplit Finset.univ A 0 deepDepth onlyPair ∧
      RootSplit Finset.univ B 0 deepDepth onlyPair ∧
      A ≠ B ∧ A ≠ Finset.univ \ B := by
  refine ⟨{0,1},{0},?_,?_,by decide,by decide⟩
  · refine ⟨by unfold IsPartitionSide; decide,1,.fork 2 (.leaf 0 3) (.leaf 1 3),
      .leaf 2 3,rfl,by decide,by decide,?_,?_,?_⟩
    · norm_num [DepthTree.positive,DepthTree.leaves]
    · intro i _
      fin_cases i <;> simp [DepthTree.leafHeight,deepDepth]
    · intro i _ j _ ne v e
      fin_cases i <;> fin_cases j <;>
        simp [DepthTree.leaves,DepthTree.lcaHeight,onlyPair] at e ⊢ <;> grind
  · refine ⟨by unfold IsPartitionSide; decide,2,.leaf 0 3,
      .fork (5/2) (.leaf 1 3) (.leaf 2 3),rfl,by decide,by decide,?_,?_,?_⟩
    · norm_num [DepthTree.positive,DepthTree.leaves]
    · intro i _
      fin_cases i <;> simp [DepthTree.leafHeight,deepDepth]
    · intro i _ j _ ne v e
      fin_cases i <;> fin_cases j <;>
        simp [DepthTree.leaves,DepthTree.lcaHeight,onlyPair] at e ⊢ <;> grind

end FragmentRefinement
