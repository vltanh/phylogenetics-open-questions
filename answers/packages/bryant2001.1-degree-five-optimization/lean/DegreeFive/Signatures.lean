module

public import DegreeFive.Residual

@[expose] public section
namespace DegreeFive
variable {α : Type*} [DecidableEq α]

attribute [local simp] Finset.insert_subset_iff Finset.singleton_subset_iff

theorem part_subset {C P : Finset (Finset α)} {V A : Finset α}
    (hP : Partition C P V) (hA : A ∈ P) : A ⊆ V := by
  intro x hx
  rw [← hP.2.2.2]
  exact Finset.mem_biUnion.mpr ⟨A, hA, hx⟩

theorem part_proper {C P : Finset (Finset α)} {V A : Finset α}
    (hP : Partition C P V) (hA : A ∈ P) (hr : 2 ≤ P.card) : A ⊂ V := by
  refine ⟨part_subset hP hA, ?_⟩
  intro hVA
  have hsub : P ⊆ {A} := by
    intro B hB
    by_cases hBA : B = A
    · simp [hBA]
    · obtain ⟨x, hxB⟩ := hP.2.1 B hB
      have hxA : x ∈ A := hVA (part_subset hP hB hxB)
      exact False.elim (Finset.disjoint_left.mp (hP.2.2.1 B hB A hA hBA) hxB hxA)
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hc
  omega

/-- A parent and two different children of any nontrivial partition are
simultaneously determined by four taxa. No choice of a binary refinement is made. -/
theorem two_child_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 2 ≤ P.card) :
    ∃ s ∈ signatures U,
      parent U C s = V ∧ child₁ U C s ∈ P ∧ child₂ U C s ∈ P ∧
      child₁ U C s ≠ child₂ U C s := by
  classical
  have eg : ∀ A : {A // A ∈ P}, ∃ p : α × α,
      p.1 ∈ A.val ∧ p.2 ∈ A.val ∧ hull U C {p.1, p.2} = A.val := by
    intro A
    obtain ⟨a, ha, b, hb, hg⟩ := cluster_pair hW (hP.1 A.property)
      (hP.2.1 A.val A.property) (hC A.val (hP.1 A.property)).2
    exact ⟨(a,b), ha, hb, hg⟩
  choose g hg using eg
  let G : Finset α := P.attach.biUnion (fun A => {(g A).1, (g A).2})
  have hGV : G ⊆ V := by
    intro x hx
    obtain ⟨A, _, hx⟩ := Finset.mem_biUnion.mp hx
    have hxA : x ∈ A.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hg A).1
      · exact (hg A).2.1
    exact part_subset hP A.property hxA
  have hGU : G ⊆ U := hGV.trans (hC V hV).2
  have hGne : G.Nonempty := by
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨A, hA⟩ := hPne
    exact ⟨(g ⟨A,hA⟩).1, Finset.mem_biUnion.mpr ⟨⟨A,hA⟩, by simp, by simp⟩⟩
  have hspan : hull U C G = V := by
    apply Finset.Subset.antisymm (hull_le hV hGV)
    intro x hxV
    rw [← hP.2.2.2] at hxV
    obtain ⟨A, hAP, hxA⟩ := Finset.mem_biUnion.mp hxV
    let A' : {A // A ∈ P} := ⟨A,hAP⟩
    have hpG : {(g A').1, (g A').2} ⊆ G := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨A', by simp, hz⟩
    have hxgen : x ∈ hull U C {(g A').1, (g A').2} := by
      rw [(hg A').2.2]
      exact hxA
    exact hull_mono hpG hxgen
  obtain ⟨a, haG, b, hbG, hab⟩ := pair_generated hW G hGne hGU
  obtain ⟨A, _, ha⟩ := Finset.mem_biUnion.mp haG
  obtain ⟨B, _, hb⟩ := Finset.mem_biUnion.mp hbG
  have haA : a ∈ A.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (hg A).1
    · exact (hg A).2.1
  have hbB : b ∈ B.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact (hg B).1
    · exact (hg B).2.1
  have hparent : hull U C {a,b} = V := hab.trans hspan
  have hAB : A.val ≠ B.val := by
    intro hAB
    have hpair : {a,b} ⊆ A.val :=
      Finset.insert_subset_iff.mpr ⟨haA, Finset.singleton_subset_iff.mpr (hAB.symm ▸ hbB)⟩
    have hVA : V ⊆ A.val := by rw [← hparent]; exact hull_le (hP.1 A.property) hpair
    exact (part_proper hP A.property hr).2 hVA
  have eA : ∃ a' ∈ A.val, hull U C {a,a'} = A.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨(g A).2, (hg A).2.1, (hg A).2.2⟩
    · exact ⟨(g A).1, (hg A).1, by simpa [Finset.pair_comm] using (hg A).2.2⟩
  have eB : ∃ b' ∈ B.val, hull U C {b,b'} = B.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨(g B).2, (hg B).2.1, (hg B).2.2⟩
    · exact ⟨(g B).1, (hg B).1, by simpa [Finset.pair_comm] using (hg B).2.2⟩
  obtain ⟨a', ha', hea⟩ := eA
  obtain ⟨b', hb', heb⟩ := eB
  refine ⟨((a,a'),(b,b')), ?_, ?_⟩
  · simp [signatures, hGU haG, hGU hbG,
      (hC A.val (hP.1 A.property)).2 ha', (hC B.val (hP.1 B.property)).2 hb']
  · exact ⟨hparent, by simpa [child₁] using hea.symm ▸ A.property,
      by simpa [child₂] using heb.symm ▸ B.property,
      by simpa [child₁, child₂, hea, heb] using hAB⟩

/-- Removing two selected children and all but two further children leaves
exactly the union of the last two. This is a literal finite-set identity. -/
theorem partition_residual {C P E : Finset (Finset α)} {V A B D F : Finset α}
    (hP : Partition C P V)
    (hset : P = insert A (insert B (insert D (insert F E))))
    (hA : A ≠ D) (hB : B ≠ D) (hF : F ≠ D)
    (hA' : A ≠ F) (hB' : B ≠ F)
    (hDE : D ∉ E) (hFE : F ∉ E) :
    V \ (A ∪ B ∪ E.biUnion id) = D ∪ F := by
  classical
  have hAP : A ∈ P := by rw [hset]; simp
  have hBP : B ∈ P := by rw [hset]; simp
  have hDP : D ∈ P := by rw [hset]; simp
  have hFP : F ∈ P := by rw [hset]; simp
  have hEP : E ⊆ P := by rw [hset]; intro X hX; simp [hX]
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hxV := (Finset.mem_sdiff.mp hx).1
    have hn := (Finset.mem_sdiff.mp hx).2
    rw [← hP.2.2.2, hset] at hxV
    simp only [Finset.biUnion_insert, id_eq, Finset.mem_union] at hxV
    simp only [Finset.mem_union, not_or] at hn
    rcases hxV with h | h | h | h | h
    · exact False.elim (hn.1.1 h)
    · exact False.elim (hn.1.2 h)
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
    · exact False.elim (hn.2 h)
  · intro hx
    rcases Finset.mem_union.mp hx with hxD | hxF
    · have hnA : x ∉ A := fun hxA =>
        Finset.disjoint_left.mp (hP.2.2.1 A hAP D hDP hA) hxA hxD
      have hnB : x ∉ B := fun hxB =>
        Finset.disjoint_left.mp (hP.2.2.1 B hBP D hDP hB) hxB hxD
      have hnE : x ∉ E.biUnion id := by
        intro hxE
        obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hxE
        have hXD : X ≠ D := by intro h; subst X; exact hDE hX
        exact Finset.disjoint_left.mp (hP.2.2.1 X (hEP hX) D hDP hXD) hxX hxD
      exact Finset.mem_sdiff.mpr ⟨part_subset hP hDP hxD, by simp [hnA, hnB, hnE]⟩
    · have hnA : x ∉ A := fun hxA =>
        Finset.disjoint_left.mp (hP.2.2.1 A hAP F hFP hA') hxA hxF
      have hnB : x ∉ B := fun hxB =>
        Finset.disjoint_left.mp (hP.2.2.1 B hBP F hFP hB') hxB hxF
      have hnE : x ∉ E.biUnion id := by
        intro hxE
        obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hxE
        have hXF : X ≠ F := by intro h; subst X; exact hFE hX
        exact Finset.disjoint_left.mp (hP.2.2.1 X (hEP hX) F hFP hXF) hxX hxF
      exact Finset.mem_sdiff.mpr ⟨part_subset hP hFP hxF, by simp [hnA, hnB, hnE]⟩

/-- Completeness of the four-taxon signature plus residual lookup. -/
theorem decomposition_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 4 ≤ P.card) :
    ∃ s ∈ signatures U, ∃ E ∈ C.powersetCard (P.card - 4),
      ∃ A ∈ residualEntries C (residual U C s E),
        parent U C s = V ∧ assemble U C s E A = P := by
  classical
  obtain ⟨s, hs, hp, hA, hB, hAB⟩ := two_child_signature hW hC hV hP (by omega)
  let A := child₁ U C s
  let B := child₂ U C s
  let P' := (P.erase A).erase B
  have hB' : B ∈ P.erase A := Finset.mem_erase.mpr ⟨Ne.symm hAB, hB⟩
  have hcardP' : P'.card = P.card - 2 := by
    change ((P.erase A).erase B).card = _
    rw [Finset.card_erase_of_mem hB', Finset.card_erase_of_mem hA]
    omega
  have htwo : 1 < P'.card := by omega
  obtain ⟨D, F, hD, hF, hDF⟩ := Finset.one_lt_card_iff.mp htwo
  have hDP : D ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
  have hFP : F ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hF).2).2
  have hDA : D ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1
  have hDB : D ≠ B := (Finset.mem_erase.mp hD).1
  have hFA : F ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hF).2).1
  have hFB : F ≠ B := (Finset.mem_erase.mp hF).1
  let E := (P'.erase D).erase F
  have hFE' : F ∈ P'.erase D := by simp [hF, Ne.symm hDF]
  have hcardE : E.card = P.card - 4 := by
    simp only [E, Finset.card_erase_of_mem hFE', Finset.card_erase_of_mem hD, hcardP']
    omega
  have hEP : E ⊆ P := by
    intro X hX
    simp only [E, P', Finset.mem_erase] at hX
    exact hX.2.2.2.2
  have hEC : E ∈ C.powersetCard (P.card - 4) :=
    Finset.mem_powersetCard.mpr ⟨hEP.trans hP.1, hcardE⟩
  have hset : P = insert A (insert B (insert D (insert F E))) := by
    ext X
    by_cases hXA : X = A
    · subst X; simp [A, hA]
    by_cases hXB : X = B
    · subst X; simp [B, hB]
    by_cases hXD : X = D
    · subst X; simp [hDP]
    by_cases hXF : X = F
    · subst X; simp [hFP]
    simp [E, P', hXA, hXB, hXD, hXF]
  have hDE : D ∉ E := by simp [E]
  have hFE : F ∉ E := by simp [E]
  have hres : residual U C s E = D ∪ F := by
    change parent U C s \ (A ∪ B ∪ E.biUnion id) = D ∪ F
    rw [hp]
    exact partition_residual hP hset hDA.symm hDB.symm hDF.symm
      hFA.symm hFB.symm hDE hFE
  have hdis := hP.2.2.1 D hDP F hFP hDF
  have hor := residual_entry_orientation (hP.1 hDP) (hP.1 hFP)
    (hP.2.1 D hDP) (hP.2.1 F hFP) hdis hres.symm
  refine ⟨s, hs, E, hEC, ?_⟩
  rcases hor with hd | hf
  · refine ⟨D, hd, hp, ?_⟩
    have hdiff : (D ∪ F) \ D = F := by
      ext x
      have hn : x ∈ F → x ∉ D := fun hf hd => Finset.disjoint_left.mp hdis hd hf
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hd | hf, hnD⟩
        · exact (hnD hd).elim
        · exact hf
      · intro hf
        exact ⟨Or.inr hf, hn hf⟩
    change insert A (insert B (insert D (insert (residual U C s E \ D) E))) = P
    rw [hres, hdiff]
    exact hset.symm
  · refine ⟨F, hf, hp, ?_⟩
    have hdiff : (D ∪ F) \ F = D := by
      ext x
      have hn : x ∈ D → x ∉ F := fun hd hf => Finset.disjoint_left.mp hdis hd hf
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hd | hf, hnF⟩
        · exact hd
        · exact (hnF hf).elim
      · intro hd
        exact ⟨Or.inl hd, hn hd⟩
    change insert A (insert B (insert F (insert (residual U C s E \ F) E))) = P
    rw [hres, hdiff, Finset.insert_comm F D]
    exact hset.symm

end DegreeFive
