module

public import GallCoverage.Colors

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
lemma pairwise_blocks {bs : List (Finset X)} (pair : bs.Pairwise Disjoint)
    {a b : Finset X} (ha : a ∈ bs) (hb : b ∈ bs) (ne : a ≠ b) : Disjoint a b := by
  induction bs with
  | nil => contradiction
  | cons u bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp ha with rfl|ha' <;> rcases List.mem_cons.mp hb with rfl|hb'
    · contradiction
    · exact head b hb'
    · exact (head a ha').symm
    · exact ih tail ha' hb'

lemma unions_disjoint {bs : List (Finset X)} (pair : bs.Pairwise Disjoint)
    {A B : Finset (Finset X)} (sa : A ⊆ bs.toFinset) (sb : B ⊆ bs.toFinset)
    (dis : Disjoint A B) : Disjoint (A.biUnion id) (B.biUnion id) := by
  refine disjoint_left.mpr ?_
  intro x ha hb
  obtain ⟨a,hA,xa⟩ := mem_biUnion.mp ha
  obtain ⟨b,hB,xb⟩ := mem_biUnion.mp hb
  have ne : a ≠ b := fun h => disjoint_left.mp dis hA (h.symm ▸ hB)
  exact disjoint_left.mp (pairwise_blocks pair (List.mem_toFinset.mp (sa hA))
    (List.mem_toFinset.mp (sb hB)) ne) xa xb

lemma hit_blocks {M : Finset (Finset X)} (T : Finset X) (sub : T ⊆ M.biUnion id) :
    ∃ E ⊆ M, E.card ≤ T.card ∧ T ⊆ E.biUnion id := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨hxt,st⟩ := insert_subset_iff.mp sub
    obtain ⟨B,hb,xb⟩ := mem_biUnion.mp hxt
    obtain ⟨E,sE,cE,hE⟩ := ih st
    refine ⟨insert B E,insert_subset_iff.mpr ⟨hb,sE⟩,?_,?_⟩
    · rw [card_insert_of_notMem hx]
      exact (card_insert_le ..).trans (Nat.add_le_add_right cE 1)
    · rw [biUnion_insert]
      exact insert_subset_iff.mpr ⟨mem_union_left _ xb,hE.trans subset_union_right⟩

lemma block_count {taxa : Finset X} {bs : List (Finset X)} {s d : ℕ}
    (pos : 0 < d) (hd : d ≤ s) (hs : s ≤ taxa.card)
    (pa : partitionsTaxa taxa (s/d) bs) : d ≤ bs.toFinset.card := by
  have b := Nat.div_pos hd pos
  have h := card_biUnion_le_card_mul bs.toFinset id (s/d)
    (fun a ha => pa.2.2 a (List.mem_toFinset.mp ha))
  rw [pa.2.1] at h
  by_contra! lt
  have h' := Nat.mul_lt_mul_of_pos_right lt b
  have := Nat.mul_div_le s d
  omega

lemma run_for_matching (taxa : Finset X) (s d : ℕ) (pos : 0 < s)
    (bs : List (Finset X)) (pa : partitionsTaxa taxa (s/d) bs)
    (F : Finset (Finset (Finset X))) (sub : F ⊆ powersetCard d bs.toFinset)
    (size : F.card ≤ taxa.card/s)
    (pair : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint a b) :
    ∃ run, partitionsTaxa taxa s run ∧ fullBinsThenRemainder s (taxa.card%s) run ∧
      ∀ E ∈ F, ∃ t ∈ run, E.biUnion id ⊆ t := by
  let gs := F.toList.map (fun E => E.biUnion id)
  have pairs : gs.Pairwise Disjoint := by
    refine List.pairwise_map.mpr ((nodup_toList _).pairwise_of_forall_ne ?_)
    intro A hA B hB ne
    have a := mem_toList.mp hA
    have b := mem_toList.mp hB
    exact unions_disjoint pa.1 (mem_powersetCard.mp (sub a)).1
      (mem_powersetCard.mp (sub b)).1 (pair A a B b ne)
  have small (g) (hg : g ∈ gs) : g ⊆ taxa ∧ g.card ≤ s := by
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hg
    obtain ⟨e,card⟩ := mem_powersetCard.mp (sub (mem_toList.mp hE))
    constructor
    · intro x hx
      obtain ⟨u,hu,xu⟩ := mem_biUnion.mp hx
      rw [←pa.2.1]
      exact mem_biUnion.mpr ⟨u,e hu,xu⟩
    · refine (card_biUnion_le_card_mul _ id (s/d)
        (fun a ha => pa.2.2 a (List.mem_toFinset.mp (e ha)))).trans ?_
      rw [card]
      exact Nat.mul_div_le s d
  have space : gs.length*s ≤ taxa.card := by
    rw [←Nat.le_div_iff_mul_le pos]
    simpa [gs] using size
  obtain ⟨run,h,h',_,cover⟩ := pad_disjoint taxa s pos gs pairs small space
  refine ⟨run,h,h',fun E he => cover _ ?_⟩
  exact List.mem_map.mpr ⟨E,mem_toList.mpr he,rfl⟩

/-- `thm:schedule` -/
theorem schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s d : ℕ) (pos : 0 < d) (capacity : d ≤ s) (within : s ≤ taxa.card) :
    let m := (taxa.card + (s/d) - 1)/(s/d)
    ∃ runs : List (List (Finset X)),
      runs.length ≤ d * (m-1).choose (d-1) + m.choose d / (taxa.card/s) + 1 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      ∀ T ⊆ taxa, T.card = d → ∃ Y ∈ runs.flatten.toFinset, T ⊆ Y := by
  intro m
  have ps := Nat.lt_of_lt_of_le pos capacity
  let K := d * (m-1).choose (d-1) + m.choose d / (taxa.card/s) + 1
  obtain ⟨bs,pa,_,len,_⟩ := pad_disjoint (X := X) taxa (s/d) (Nat.div_pos capacity pos)
    [] (by simp) (by simp) (by simp)
  let M := bs.toFinset
  have cm : M.card ≤ m := (List.toFinset_card_le bs).trans len.le
  have budget : d * (M.card-1).choose (d-1) + M.card.choose d/(taxa.card/s) < K :=
    Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right cm 1)))
      (Nat.div_le_div_right (Nat.choose_le_choose _ cm)))
  let F := powersetCard d M
  obtain ⟨paint,size,pair⟩ := capacity_coloring M d _ K (Nat.div_pos within ps) budget F Subset.rfl
  have pack (c : Fin K) := run_for_matching taxa s d ps bs pa (F.filter (fun a => paint a = c))
    (filter_subset ..) (size c) (fun a ha b hb ne => pair a (mem_filter.mp ha).1 b
      (mem_filter.mp hb).1 ne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  choose run h using pack
  refine ⟨univ.toList.map run,?_,?_,?_⟩
  · simp [K]
  · intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨(h c).1,(h c).2.1⟩
  · intro T ht et
    obtain ⟨E,se,ce,hit⟩ := hit_blocks (M := M) T (by rw [show M.biUnion id = taxa from pa.2.1]; exact ht)
    obtain ⟨A,sa,am,ca⟩ := exists_subsuperset_card_eq se (ce.trans et.le)
      (block_count pos capacity within pa)
    have ha : A ∈ F := mem_powersetCard.mpr ⟨am,ca⟩
    obtain ⟨Y,hY,sub⟩ := (h (paint A)).2.2 A (mem_filter.mpr ⟨ha,rfl⟩)
    refine ⟨Y,List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨run (paint A),
      List.mem_map.mpr ⟨paint A,by simp,rfl⟩,hY⟩),?_⟩
    intro x hx
    obtain ⟨B,hB,xB⟩ := mem_biUnion.mp (hit hx)
    exact sub (mem_biUnion.mpr ⟨B,sa hB,xB⟩)

end GallCoverageProof
