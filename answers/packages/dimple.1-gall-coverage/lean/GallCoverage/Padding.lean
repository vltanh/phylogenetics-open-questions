module

public import GallCoverage.Capacity

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X : Type*} [DecidableEq X]

lemma list_capacity (s : ℕ) (gs : List (Finset X)) (small : ∀ g ∈ gs, g.card ≤ s) :
    (gs.toFinset.biUnion id).card ≤ gs.length*s := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h := small g (by simp)
    have h' := ih (fun t ht => small _ (List.mem_cons_of_mem _ ht))
    rw [List.toFinset_cons,biUnion_insert,List.length_cons,Nat.succ_mul]
    exact (card_union_le _ _).trans (by simp only [id]; omega)

lemma member_in_union (gs : List (Finset X)) (g : Finset X) (hg : g ∈ gs) :
    g ⊆ gs.toFinset.biUnion id :=
  fun _ hx => mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr hg,hx⟩

lemma split_pack (taxa : Finset X) (s : ℕ) (gs : List (Finset X))
    (enough : s ≤ taxa.card) (pair : gs.Pairwise Disjoint)
    (small : ∀ g ∈ gs, g ⊆ taxa ∧ g.card ≤ s) (space : gs.length*s ≤ taxa.card) :
    ∃ chunk ⊆ taxa, chunk.card = s ∧
      (∀ g ∈ gs, g ⊆ chunk ∨ g ∈ gs.tail) ∧
      gs.tail.Pairwise Disjoint ∧ (∀ g ∈ gs.tail, g ⊆ taxa \ chunk ∧ g.card ≤ s) ∧
      gs.tail.length*s ≤ (taxa \ chunk).card := by
  cases gs with
  | nil =>
    obtain ⟨B,_,hB,cB⟩ := exists_subsuperset_card_eq (empty_subset taxa) (by simp) enough
    exact ⟨B,hB,cB,by simp⟩
  | cons g gs =>
    have tail (u) (hu : u ∈ gs) := small u (List.mem_cons_of_mem _ hu)
    let held := gs.toFinset.biUnion id
    have gfree : g ⊆ taxa \ held := fun _ hx => mem_sdiff.mpr
      ⟨(small g (by simp)).1 hx,disjoint_left.mp (first_disjoint _ _ pair) hx⟩
    rw [List.length_cons,Nat.succ_mul] at space
    have size : held.card ≤ gs.length*s := list_capacity _ _ fun u hu => (tail u hu).2
    have count : s ≤ (taxa \ held).card := by
      have := card_le_card_sdiff_add_card (s := taxa) (t := held)
      omega
    obtain ⟨B,gB,hB,cB⟩ := exists_subsuperset_card_eq gfree (small _ (by simp)).2 count
    have sub : B ⊆ taxa := hB.trans sdiff_subset
    refine ⟨B,sub,cB,?_,(List.pairwise_cons.mp pair).2,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact Or.inl gB
      · exact Or.inr h
    · intro u hu
      refine ⟨?_,(tail u hu).2⟩
      intro x hx
      exact mem_sdiff.mpr ⟨(tail u hu).1 hx,fun h =>
        (mem_sdiff.mp (hB h)).2 (member_in_union _ _ hu hx)⟩
    · rw [card_sdiff_of_subset sub,cB,List.tail_cons]
      omega

lemma small_packing (taxa : Finset X) (s : ℕ) (pos : 0 < s) (few : taxa.card < s) :
    ∃ run, partitionsTaxa taxa s run ∧ fullBinsThenRemainder s (taxa.card%s) run ∧
      run.length = (taxa.card+s-1)/s := by
  rw [Nat.mod_eq_of_lt few]
  by_cases empty : taxa = ∅
  · subst taxa
    refine ⟨[],by simp [partitionsTaxa],⟨[],[],by simp⟩,?_⟩
    simp only [card_empty,zero_add,List.length_nil]
    rw [Nat.div_eq_of_lt (by omega)]
  · have pos' := card_pos.mpr (ne_empty_iff_nonempty.mp empty)
    refine ⟨[taxa],by simp [partitionsTaxa,few.le],⟨[],[taxa],by simp [Nat.ne_of_gt pos']⟩,?_⟩
    rw [show taxa.card+s-1 = taxa.card-1+s by omega,Nat.add_div_right _ pos,
      Nat.div_eq_of_lt (show taxa.card-1 < s by omega)]
    simp

lemma prepend_chunk {taxa B : Finset X} {s : ℕ} {run : List (Finset X)}
    (pos : 0 < s) (sub : B ⊆ taxa) (size : B.card = s)
    (pa : partitionsTaxa (taxa \ B) s run)
    (norm : fullBinsThenRemainder s ((taxa \ B).card%s) run)
    (len : run.length = ((taxa \ B).card+s-1)/s) :
    partitionsTaxa taxa s (B::run) ∧ fullBinsThenRemainder s (taxa.card%s) (B::run) ∧
      (B::run).length = (taxa.card+s-1)/s := by
  have eq : taxa.card = (taxa \ B).card + s := by
    rw [card_sdiff_of_subset sub,← size,Nat.sub_add_cancel (card_le_card sub)]
  refine ⟨⟨List.pairwise_cons.mpr ⟨?_,pa.1⟩,?_,?_⟩,?_,?_⟩
  · intro t ht
    have h := member_in_union run t ht
    rw [pa.2.1] at h
    exact disjoint_sdiff.mono_right h
  · rw [List.toFinset_cons,biUnion_insert,pa.2.1,id,union_sdiff_of_subset sub]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact size.le
    · exact pa.2.2 _ h
  · obtain ⟨bins,tail,he,all,rest⟩ := norm
    rw [eq,Nat.add_mod_right]
    refine ⟨B::bins,tail,by rw [he]; rfl,?_,rest⟩
    simpa [size] using all
  · rw [List.length_cons,len,show taxa.card+s-1 = (taxa \ B).card+s-1+s by omega,
      Nat.add_div_right _ pos]

/-- `lem:pack` -/
theorem pad_disjoint {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (pos : 0 < s) (gs : List (Finset X))
    (pair : gs.Pairwise Disjoint) (small : ∀ g ∈ gs, g ⊆ taxa ∧ g.card ≤ s)
    (space : gs.length*s ≤ taxa.card) :
    ∃ run, partitionsTaxa taxa s run ∧ fullBinsThenRemainder s (taxa.card%s) run ∧
      run.length = (taxa.card+s-1)/s ∧ ∀ g ∈ gs, ∃ t ∈ run, g ⊆ t := by
  by_cases enough : s ≤ taxa.card
  · obtain ⟨B,sub,size,pro,tail,small',space'⟩ := split_pack taxa s gs enough pair small space
    obtain ⟨run,pa,norm,len,hs⟩ := pad_disjoint (taxa \ B) s pos gs.tail tail small' space'
    obtain ⟨pa',norm',len'⟩ := prepend_chunk pos sub size pa norm len
    refine ⟨B::run,pa',norm',len',?_⟩
    intro g hg
    rcases pro g hg with h|h
    · exact ⟨B,by simp,h⟩
    obtain ⟨t,ht,hs⟩ := hs g h
    exact ⟨t,List.mem_cons_of_mem _ ht,hs⟩
  · obtain ⟨run,pa,norm,len⟩ := small_packing taxa s pos (by omega)
    have empty : gs = [] := by
      cases gs with
      | nil => rfl
      | cons g gs =>
        rw [List.length_cons,Nat.succ_mul] at space
        omega
    exact ⟨run,pa,norm,len,by simp [empty]⟩
termination_by taxa.card
decreasing_by rw [card_sdiff_of_subset sub,size]; omega

end GallCoverageProof
