module

public import AnomalyScore.Cluster

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {r : X} {S : QuartetTree X → Prop} {T : Finset (Finset X)}

omit [Fintype X] in
theorem ballots_true {a y z : X} (h : ({a,y,r,z} : Finset X).card = 4) :
    ballots r S a y z = true ↔ S (quartetTree a y r z h) := by
  classical
  simp [ballots, h]

theorem Predicts.exclusive (hS : Predicts S) (r : X) : Exclusive (ballots r S) := by
  intro a y z h₁ h₂
  by_cases h : ({a,y,r,z} : Finset X).card = 4
  · obtain ⟨hay,har,haz,hyr,hyz,hrz⟩ := Finset.ne_of_card_four h
    have h' := card_four_of_ne haz har hay hrz.symm hyz.symm hyr.symm
    refine hS _ ((ballots_true h).mp h₁) _ (QuartetTree.mem_alternatives.mpr ⟨?_, ?_⟩)
      ((ballots_true h').mp h₂)
    · simp only [quartetTree_taxa]
      ext
      simp
      tauto
    · intro he
      have hin : {a,z} ∈ (quartetTree a y r z h).val := by
        rw [← he, quartetTree_val]
        exact mem_insert_self _ _
      rw [quartetTree_val, mem_insert, mem_singleton] at hin
      rcases hin with heq | heq
      · have hmh : z ∈ ({a,y} : Finset X) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp [Ne.symm haz, Ne.symm hyz] at hmh
      · have hmh : a ∈ ({r,z} : Finset X) := heq ▸ mem_insert_self _ _
        simp [har, haz] at hmh
  · simp [ballots, h] at h₁

theorem winner_predicts (w : QuartetTree X → ℝ) : Predicts (Winner w) := by
  intro s hs t ht hut
  obtain ⟨he,hne⟩ := QuartetTree.mem_alternatives.mp ht
  exact (hs t ht).not_ge (hut s (QuartetTree.mem_alternatives.mpr ⟨he.symm,hne.symm⟩)).le

/-- `thm:start` Correct classifications on the target tree's displayed quartets suffice. -/
theorem scan_resolves (r : X) (hT : IsUnrootedTree T) (hS : Predicts S)
    (hp : ∀ s : QuartetTree X, r ∈ s.taxa → Displays T s → S s) :
    IsResolutionOf (scan r (ballots r S)) T := by
  have hb := hS.exclusive r
  have keep {A : Finset X} (ha : A ∈ T) (hn : r ∉ A) :
      A ∈ clusters r (ballots r S) ∧ A ≠ univ := by
    refine ⟨(mem_clusters hb).mpr (.inr (.inr ⟨hT.nonempty_of_mem ha,hn,?_⟩)),
      fun he => hn (he.symm ▸ mem_univ _)⟩
    intro a ha' y hy hya z hz
    obtain ⟨hz',hzr⟩ := mem_out.mp hz
    have h4 := card_four_of_ne hya.symm (ne_of_mem_of_not_mem ha' hn)
      (ne_of_mem_of_not_mem ha' hz') (ne_of_mem_of_not_mem hy hn)
      (ne_of_mem_of_not_mem hy hz') hzr.symm
    refine (ballots_true h4).mpr (hp _ (by simp [quartetTree_taxa]) ⟨A, ha, ?_⟩)
    rw [quartetTree_taxa, quartetTree_val]
    have he : A ∩ {a,y,r,z} = {a,y} := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    rw [he]
    exact mem_insert_self _ _
  refine ⟨scan_tree _ hb, ?_⟩
  intro A hA
  apply mem_unroot.mpr
  by_cases hr : r ∈ A
  · exact .inr (keep (hT.compl_mem hA) (by simp [hr]))
  · exact .inl (keep hA hr)

/-- `thm:start` Centered scores supply a starting resolution from a fixed root taxon. -/
theorem start_resolves (r : X) (p : QuartetTree X → ℝ) (hT : IsUnrootedTree T)
    (hp : ∀ s : QuartetTree X, r ∈ s.taxa → Displays T s → Winner (square p) s) :
    IsResolutionOf (start r p) T :=
  scan_resolves r hT (winner_predicts _) hp

/-- `lem:binary` Each unrooted tree admits a binary refinement. -/
theorem binary_extension (hT : IsUnrootedTree T) :
    ∃ B, IsBinaryTree B ∧ T ⊆ B := by
  classical
  let F := univ.filter (fun B : Finset (Finset X) => IsUnrootedTree B ∧ T ⊆ B)
  have ht : T ∈ F := mem_filter.mpr ⟨mem_univ _, hT, Subset.rfl⟩
  obtain ⟨B,hB,hm⟩ := exists_max_image F card ⟨_,ht⟩
  obtain ⟨_,hu,hs⟩ := mem_filter.mp hB
  refine ⟨B, ?_, hs⟩
  by_contra hn
  obtain ⟨B',hu',hs'⟩ := exists_ssubset_of_not_isBinaryTree hu hn
  exact (card_lt_card hs').not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, hu', hs.trans hs'.1⟩))

end AnomalyScore
