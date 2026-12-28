module

public import GallCoverage.Ideal

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {I : Type*}

lemma bin_sub (w : I → ℕ) (L : List I) (s : ℕ) :
    (firstBin w s L).Sublist L ∧ ((firstBin w s L).map w).sum ≤ s := by
  induction L generalizing s with
  | nil => simp [firstBin]
  | cons i L ih =>
    rw [firstBin]
    split
    next h =>
      obtain ⟨hs,hl⟩ := ih (s-w i)
      exact ⟨hs.cons_cons _,by rw [List.map_cons,List.sum_cons]; omega⟩
    next =>
      obtain ⟨hs,hl⟩ := ih s
      exact ⟨hs.cons _,hl⟩

lemma force_prefix (w : I → ℕ) (first rest : List I) (s : ℕ)
    (fits : (first.map w).sum ≤ s) :
    first ⊆ firstBin w s (first ++ rest) := by
  induction first generalizing s with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons] at fits
    rw [List.cons_append,firstBin,ite_eq_left (by omega)]
    exact List.cons_subset_cons _ (ih _ (by omega))

/-- `lem:force` -/
theorem first_bin_reach {I : Type*} [DecidableEq I]
    (pool : Finset I) (w : I → ℕ) (s : ℕ) (B : Finset I) :
    B ∈ feasible pool w s ↔
      ∃ L : List I, L.Nodup ∧ L.toFinset = pool ∧ B ⊆ (firstBin w s L).toFinset := by
  simp only [feasible,mem_filter,mem_powerset]
  constructor
  · rintro ⟨sub,h⟩
    refine ⟨firstOrder pool B,List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩,?_,?_⟩
    · intro x hx y hy eq
      subst y
      exact (mem_sdiff.mp (mem_toList.mp hy)).2 (mem_toList.mp hx)
    · rw [firstOrder,List.toFinset_append,toList_toFinset,toList_toFinset,union_sdiff_of_subset sub]
    · intro i hi
      apply List.mem_toFinset.mpr
      refine force_prefix w B.toList (pool \ B).toList s ?_ (mem_toList.mpr hi)
      rwa [←List.sum_toFinset w (nodup_toList _),toList_toFinset]
  · rintro ⟨L,nd,rfl,sub⟩
    obtain ⟨le,h⟩ := bin_sub w L s
    refine ⟨sub.trans (fun i hi => List.mem_toFinset.mpr (le.subset (List.mem_toFinset.mp hi))),?_⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans ?_
    rwa [List.sum_toFinset w (nd.sublist le)]

/-- `thm:weighted` -/
theorem weighted_coverage {X W N G R I : Type*} [DecidableEq I] [DecidableEq X]
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (proj : hereditary record) (pool : Finset I) (w : I → ℕ)
    (label : I → Finset X) (s : ℕ) :
    (∃ runs : Finset (List I), (∀ L ∈ runs, L.Nodup ∧ L.toFinset = pool) ∧
      identifies top aux record
        (runs.image (fun L => (firstBin w s L).toFinset.biUnion label))) ↔
    ∀ a b, aux a = aux b → top a ≠ top b →
      ∃ A, witness record a b A ∧ ∃ B ∈ feasible pool w s, A ⊆ B.biUnion label := by
  constructor
  · rintro ⟨runs,legal,h⟩ a b he ne
    obtain ⟨A,wa,Y,hy,sub⟩ := (ideal_criterion top aux record _ proj).mp h a b he ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hy
    obtain ⟨nd,eq⟩ := legal _ hL
    exact ⟨A,wa,_,(first_bin_reach _ _ _ _).mpr ⟨L,nd,eq,Subset.rfl⟩,sub⟩
  · intro h
    let F := feasible pool w s
    have ex (B : F) : ∃ L : List I, L.Nodup ∧ L.toFinset = pool ∧
        B.val ⊆ (firstBin w s L).toFinset := (first_bin_reach _ _ _ _).mp B.property
    choose run hrun using ex
    refine ⟨F.attach.image run,?_,(ideal_criterion top aux record _ proj).mpr ?_⟩
    · intro L hL
      obtain ⟨i,_,rfl⟩ := mem_image.mp hL
      exact ⟨(hrun i).1,(hrun i).2.1⟩
    · intro a b he ne
      obtain ⟨A,wa,B,hB,sub⟩ := h a b he ne
      let i : F := ⟨B,hB⟩
      have hit : run i ∈ F.attach.image run := mem_image.mpr ⟨i,mem_attach F _,rfl⟩
      exact ⟨A,wa,_,mem_image_of_mem _ hit,
        sub.trans (biUnion_subset_biUnion_of_subset_left _ (hrun i).2.2)⟩

/-- `lem:force` -/
theorem capacity_barrier {X W N G R I : Type*} [DecidableEq X]
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (proj : hereditary record) (pool : Finset I) (w : I → ℕ)
    (label : I → Finset X) (s : ℕ) :
    identifies top aux record (menu pool w label s) ↔
    ∀ a b, aux a = aux b → top a ≠ top b →
      ∃ A, witness record a b A ∧ ∃ B ∈ feasible pool w s, A ⊆ B.biUnion label := by
  rw [ideal_criterion top aux record _ proj]
  simp only [menu,exists_mem_image]

end GallCoverageProof
