import GuideTies.Minimum

namespace GuideTies

lemma strictRun_is_run {d : Matrix} {P : Partition} {trace : List Event}
    (h : StrictRun d P trace) : Run d P trace := by
  induction h with
  | done hs => exact Run.done hs
  | cons hm _ ih => exact Run.cons hm.1 ih

/-- Every finite valid state has a complete legal continuation. -/
theorem exists_run (d : Matrix) (P : Partition) (hP : WellFormed P) :
    ∃ trace, Run d P trace := by
  have aux : ∀ n : ℕ, ∀ Q : Partition, Q.card = n → WellFormed Q →
      ∃ trace, Run d Q trace := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q hcard hQ
      by_cases hsmall : Q.card ≤ 1
      · exact ⟨[], Run.done hsmall⟩
      · obtain ⟨A, B, hm⟩ := minimum_exists d Q (by omega)
        have hnew : (join Q A B).card < n := by
          have hc := join_card hQ hm.1 hm.2.1 hm.2.2.1
          omega
        obtain ⟨tail, ht⟩ := ih _ hnew (join Q A B) rfl
          (join_wellFormed hQ hm.1 hm.2.1 hm.2.2.1)
        exact ⟨(A, B) :: tail, Run.cons hm ht⟩
  exact aux P.card P rfl hP

/-- A current cluster is never split by a later clade. -/
theorem output_atomic {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace)
    {C X : Block} (hC : C ∈ P) (hX : X ∈ clades trace) :
    C ⊆ X ∨ Disjoint C X := by
  induction trace generalizing P C X with
  | nil => simp [clades] at hX
  | cons e tail ih =>
    rcases e with ⟨A, B⟩
    cases hr with
    | cons hm ht =>
      have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
      rcases Finset.mem_insert.mp hX with rfl | hx
      · by_cases hCA : C = A
        · subst C
          exact Or.inl Finset.subset_union_left
        by_cases hCB : C = B
        · subst C
          exact Or.inl Finset.subset_union_right
        exact Or.inr (Finset.disjoint_union_right.mpr
          ⟨hP.2 C hC A hm.1 hCA, hP.2 C hC B hm.2.1 hCB⟩)
      · by_cases hCA : C = A
        · subst C
          rcases ih hQ ht (joined_mem P A B) hx with hs | hd
          · exact Or.inl (Finset.Subset.trans Finset.subset_union_left hs)
          · exact Or.inr (Finset.disjoint_left.mpr (by
              intro x hxa hxx
              exact Finset.disjoint_left.mp hd (Finset.mem_union_left B hxa) hxx))
        by_cases hCB : C = B
        · subst C
          rcases ih hQ ht (joined_mem P A B) hx with hs | hd
          · exact Or.inl (Finset.Subset.trans Finset.subset_union_right hs)
          · exact Or.inr (Finset.disjoint_left.mpr (by
              intro x hxb hxx
              exact Finset.disjoint_left.mp hd (Finset.mem_union_right A hxb) hxx))
        exact ih hQ ht (retained_mem P A B C hC hCA hCB) hx

lemma union_cannot_fit_left {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    ¬ (A ∪ B ⊆ A ∨ Disjoint (A ∪ B) A) := by
  intro h
  rcases h with hs | hd
  · obtain ⟨b, hb⟩ := hP.1 B hB
    have hba := hs (Finset.mem_union_right A hb)
    exact Finset.disjoint_left.mp (hP.2 B hB A hA hAB.symm) hb hba
  · obtain ⟨a, ha⟩ := hP.1 A hA
    exact Finset.disjoint_left.mp hd (Finset.mem_union_left B ha) ha

/-- No subsequent merge recreates one of the current roots. -/
lemma output_not_root {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace)
    {C : Block} (hC : C ∈ P) : C ∉ clades trace := by
  induction trace generalizing P C with
  | nil => simp [clades]
  | cons e tail ih =>
    rcases e with ⟨A, B⟩
    cases hr with
    | cons hm ht =>
      have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
      intro hx
      rcases Finset.mem_insert.mp hx with hCU | hx
      · apply union_not_mem hP hm.1 hm.2.1 hm.2.2.1
        exact hCU ▸ hC
      · by_cases hCA : C = A
        · subst C
          exact union_cannot_fit_left hP hm.1 hm.2.1 hm.2.2.1
            (output_atomic hQ ht (joined_mem P A B) hx)
        by_cases hCB : C = B
        · subst C
          have ha := output_atomic hQ ht (joined_mem P A B) hx
          rw [Finset.union_comm A B] at ha
          exact union_cannot_fit_left hP hm.2.1 hm.1 hm.2.2.1.symm ha
        exact ih hQ ht (retained_mem P A B C hC hCA hCB) hx

/-- A legal first merge may be moved to the front of an audited run.  The
remaining run is still audited and has exactly the remaining output clades. -/
theorem strip_run {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : StrictRun d P trace)
    {C D : Block} (hm : Minimum d P C D) :
    ∃ tail, StrictRun d (join P C D) tail ∧
      clades trace = insert (C ∪ D) (clades tail) := by
  induction trace generalizing P C D with
  | nil =>
    cases hr with
    | done hs => have hmcard := minimum_card hm; omega
  | cons e trace ih =>
    rcases e with ⟨A, B⟩
    cases hr with
    | cons hs ht =>
      rcases same_or_disjoint hs hm with ⟨hAC, hBD⟩ | ⟨hAD, hBC⟩ |
          ⟨hAC, hAD, hBC, hBD⟩
      · subst C
        subst D
        exact ⟨trace, ht, rfl⟩
      · subst D
        subst C
        refine ⟨trace, ?_, ?_⟩
        · simpa only [join_swap P B A] using ht
        · simp only [clades, Finset.union_comm]
      · obtain ⟨hm', hs', hdiamond⟩ := strict_diamond hP hs hm hAC hAD hBC hBD
        obtain ⟨tail, htail, hout⟩ := ih
          (join_wellFormed hP hs.1.1 hs.1.2.1 hs.1.2.2.1) ht hm'
        refine ⟨(A, B) :: tail, StrictRun.cons hs' ?_, ?_⟩
        · rw [← hdiamond]
          exact htail
        · simp only [clades, hout, Finset.insert_comm]

/-- One audited run certifies all binary guide hierarchies at once. -/
theorem strict_run_unique {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : StrictRun d P trace) :
    UniqueOutput d P (clades trace) := by
  intro other ho
  induction other generalizing P trace with
  | nil =>
    cases ho with
    | done hsmall =>
      cases hr with
      | done _ => rfl
      | cons hs _ => have hc := minimum_card hs.1; omega
  | cons e other ih =>
    rcases e with ⟨C, D⟩
    cases ho with
    | cons hm ht =>
      obtain ⟨tail, htail, hout⟩ := strip_run hP hr hm
      have heq := ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1) htail ht
      simpa only [clades, heq] using hout.symm

/-- A shared minimum produces an alternative complete guide excluding the
reference merge's clade; later merging cannot repair this difference. -/
theorem collision_counterrun {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C : Block} (hAB : Minimum d P A B) (hAC : Minimum d P A C)
    (hBC : B ≠ C) :
    ∃ trace, Run d P trace ∧ A ∪ B ∉ clades trace := by
  have hQ := join_wellFormed hP hAC.1 hAC.2.1 hAC.2.2.1
  obtain ⟨tail, ht⟩ := exists_run d (join P A C) hQ
  have hc := union_collision hP hAB.1 hAB.2.1 hAC.2.1
    hAB.2.2.1 hAC.2.2.1 hBC
  refine ⟨(A, C) :: tail, Run.cons hAC ht, ?_⟩
  intro hm
  rcases Finset.mem_insert.mp hm with heq | hmem
  · apply hc.1
    exact le_of_eq heq.symm
  · rcases output_atomic hQ ht (joined_mem P A C) hmem with hs | hd
    · exact hc.1 hs
    · exact hc.2 hd

lemma nonisolated_counterrun {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B : Block} (hm : Minimum d P A B) (hbad : ¬ Isolated d P A B) :
    ∃ trace, Run d P trace ∧ A ∪ B ∉ clades trace := by
  classical
  unfold Isolated at hbad
  obtain ⟨C, hbad⟩ := not_forall.mp hbad
  rcases not_imp.mp hbad with ⟨hC, hbad⟩
  rcases not_imp.mp hbad with ⟨hCA, hbad⟩
  rcases not_imp.mp hbad with ⟨hCB, hbad⟩
  rcases not_and_or.mp hbad with ha | hb
  · have heq : average d A C = average d A B :=
      le_antisymm (le_of_not_gt ha) (hm.2.2.2 A hm.1 C hC hCA.symm)
    have hAC : Minimum d P A C := by
      refine ⟨hm.1, hC, hCA.symm, ?_⟩
      intro X hX Y hY hXY
      rw [heq]
      exact hm.2.2.2 X hX Y hY hXY
    exact collision_counterrun hP hm hAC hCB.symm
  · have heq : average d B C = average d A B :=
      le_antisymm (le_of_not_gt hb) (hm.2.2.2 B hm.2.1 C hC hCB.symm)
    have hBC : Minimum d P B C := by
      refine ⟨hm.2.1, hC, hCB.symm, ?_⟩
      intro X hX Y hY hXY
      rw [heq]
      exact hm.2.2.2 X hX Y hY hXY
    obtain ⟨trace, ht, hnot⟩ := collision_counterrun hP (minimum_swap hm) hBC hCA.symm
    exact ⟨trace, ht, by simpa only [Finset.union_comm B A] using hnot⟩

/-- Exact one-run characterization, with no quantification over undiscovered
states in the audit condition.  The same literal trace appears on both sides. -/
theorem audit_iff_unique {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace) :
    StrictRun d P trace ↔ UniqueOutput d P (clades trace) := by
  constructor
  · exact strict_run_unique hP
  · intro hu
    induction trace generalizing P with
    | nil =>
      cases hr with
      | done hs => exact StrictRun.done hs
    | cons e tail ih =>
      rcases e with ⟨A, B⟩
      cases hr with
      | cons hm ht =>
        have hs : Isolated d P A B := by
          by_contra hbad
          obtain ⟨other, ho, hnot⟩ := nonisolated_counterrun hP hm hbad
          have heq := hu other ho
          apply hnot
          rw [heq]
          exact Finset.mem_insert_self _ _
        have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
        have huQ : UniqueOutput d (join P A B) (clades tail) := by
          intro other ho
          have heq := hu ((A, B) :: other) (Run.cons hm ho)
          have hn1 := output_not_root hQ ho (joined_mem P A B)
          have hn2 := output_not_root hQ ht (joined_mem P A B)
          have herase := congrArg (fun H : Finset Block => H.erase (A ∪ B)) heq
          simpa only [clades, Finset.erase_insert hn1, Finset.erase_insert hn2] using herase
        exact StrictRun.cons ⟨hm, hs⟩ (ih hQ ht huQ)

theorem project_twice {A B : Block} (hab : A ⊆ B) (y : Profile) :
    projectRows A (projectRows B y) = projectRows A y := by
  induction y with
  | nil => rfl
  | cons c cs ih =>
    have hk : keepRows A (keepRows B c) = keepRows A c := by
      ext x
      simp only [keepRows, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hab h.2⟩,h.2⟩⟩
    by_cases he : keepRows B c = ∅
    · have ha : keepRows A c = ∅ := by rw [← hk, he]; simp [keepRows]
      simp [projectRows, he, ha, ih]
    · simp [projectRows, he, hk, ih]

lemma support_step {P : Partition} {A B : Block} {z : Profile} {f : Profiles}
    (h : Supported P f) (hz : projectRows (A ∪ B) z = z) :
    Supported (join P A B) (storeProfile f (A ∪ B) z) := by
  intro X hX
  by_cases he : X = A ∪ B
  · simpa [he,storeProfile] using hz
  · have hx := ((mem_join _ _ _ _).mp hX).resolve_left he
    simpa [storeProfile,he] using h X hx.1

theorem align_trace {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    (hM : Progressive M) (hP : WellFormed P) (hne : P.Nonempty) (hf : Supported P f) :
    ∀ trace, Run d P trace → ∃ y, Aligned d M P f trace y := by
  intro trace ht
  induction ht generalizing f with
  | @done Q small =>
    obtain ⟨A,rfl⟩ := Finset.card_eq_one.mp (show Q.card = 1 by
      have := Finset.card_pos.mpr hne
      omega)
    exact ⟨_, Aligned.done⟩
  | @cons Q A B tail hm _ ih =>
    obtain ⟨z,hz⟩ := hM.total A B (f A) (f B)
      (hP.2 A hm.1 B hm.2.1 hm.2.2.1) (hf _ hm.1) (hf _ hm.2.1)
    have hs := (hM.preserve _ _ _ _ _ hz).2.2
    obtain ⟨y,hy⟩ := ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1)
      ⟨_,joined_mem _ _ _⟩ (support_step hf hs)
    exact ⟨y,Aligned.step hm hz hy⟩

lemma align_exists {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    (hM : Progressive M) (hP : WellFormed P) (hne : P.Nonempty) (hf : Supported P f) :
    ∃ t y, Aligned d M P f t y := by
  obtain ⟨t,ht⟩ := exists_run d P hP
  exact ⟨t,align_trace hM hP hne hf t ht⟩

lemma guide_run {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles} {y : Profile}
    {t : List Event} (h : Aligned d M P f t y) : Run d P t := by
  induction h with
  | done => exact Run.done (by simp)
  | step hm _ _ ih => exact Run.cons hm ih

theorem recover_profile {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    {t : List Event} (run : Aligned d M P f t y) : ∀ C ∈ P, projectRows C y = f C := by
  induction run with
  | @done A f =>
    intro C hc
    rw [Finset.mem_singleton.mp hc]
    exact hf A (by simp)
  | @step Q g A B z y t hm hz _ ih =>
    obtain ⟨ha,hb,hs⟩ := hM.preserve _ _ _ _ _ hz
    have h := ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1) (support_step hf hs)
    have hu : projectRows (A ∪ B) y = z := by
      simpa [storeProfile] using h _ (joined_mem _ _ _)
    intro C hc
    by_cases hca : C = A
    · subst C
      rw [← project_twice (Finset.subset_union_left (s₁ := A) (s₂ := B)) y,hu,ha]
    by_cases hcb : C = B
    · subst C
      rw [← project_twice (Finset.subset_union_right (s₁ := A) (s₂ := B)) y,hu,hb]
    have hcu : C ≠ A ∪ B := fun e => union_not_mem hP hm.1 hm.2.1 hm.2.2.1 (e ▸ hc)
    simpa [storeProfile,hcu] using h C (retained_mem Q A B C hc hca hcb)

lemma joined_rows {d : Matrix} {P : Partition} {A B : Block} (hm : Minimum d P A B) :
    (join P A B).biUnion id = P.biUnion id := by
  ext x
  simp only [Finset.mem_biUnion,id_eq,mem_join]
  constructor
  · rintro ⟨C,(rfl | ⟨hC,_,_⟩),hx⟩
    · rcases Finset.mem_union.mp hx with ha|hb
      · exact ⟨A,hm.1,ha⟩
      · exact ⟨B,hm.2.1,hb⟩
    · exact ⟨C,hC,hx⟩
  · rintro ⟨C,hC,hx⟩
    by_cases ha : C = A
    · exact ⟨_, Or.inl rfl, Finset.mem_union_left B (ha ▸ hx)⟩
    by_cases hb : C = B
    · exact ⟨_, Or.inl rfl, Finset.mem_union_right A (hb ▸ hx)⟩
    exact ⟨C,Or.inr ⟨hC,ha,hb⟩,hx⟩

lemma final_rows {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles} {y : Profile}
    (hM : Progressive M) (hf : Supported P f) {t : List Event} (run : Aligned d M P f t y) :
    projectRows (P.biUnion id) y = y := by
  induction run with
  | @done A f => simpa using hf A (by simp)
  | step hm hz _ ih =>
    rw [← joined_rows hm]
    exact ih (support_step hf (hM.preserve _ _ _ _ _ hz).2.2)

lemma stable_next {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles} {y : Profile}
    {A B : Block} {z : Profile} (h : StableAlignment d M P f y)
    (hm : Minimum d P A B) (hz : M A B (f A) (f B) z) :
    StableAlignment d M (join P A B) (storeProfile f (A ∪ B) z) y :=
  fun _ w hw => h _ w (Aligned.step hm hz hw)

lemma stable_implies_local {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    (h : StableAlignment d M P f y) : LocalAgreement d M P y := by
  intro Q hq
  induction hq generalizing f with
  | @refl Q =>
    intro A B hm z hz
    obtain ⟨_,w,hw⟩ := align_exists (d := d) hM hP ⟨A,hm.1⟩ hf
    have eq := recover_profile hM hP hf hw
    rw [h _ w hw] at eq
    rw [eq A hm.1,eq B hm.2.1] at hz
    have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
    have hF := support_step (A := A) (B := B) hf (hM.preserve _ _ _ _ _ hz).2.2
    obtain ⟨_,v,hv⟩ := align_exists (d := d) hM hQ ⟨_,joined_mem _ _ _⟩ hF
    have hvy := stable_next h hm hz _ v hv
    have hex := recover_profile hM hQ hF hv _ (joined_mem _ _ _)
    simpa [hvy, storeProfile] using hex.symm
  | @step Q S A B hm _ ih =>
    obtain ⟨z,hz⟩ := hM.total A B (f A) (f B)
      (hP.2 A hm.1 B hm.2.1 hm.2.2.1) (hf _ hm.1) (hf _ hm.2.1)
    exact ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1)
      (support_step hf (hM.preserve _ _ _ _ _ hz).2.2) (stable_next h hm hz)

lemma local_forces_output {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y z : Profile} (h : LocalAgreement d M P y) (hr : projectRows (P.biUnion id) y = y)
    (he : ∀ C ∈ P, projectRows C y = f C) {t : List Event} (run : Aligned d M P f t z) :
    z = y := by
  induction run with
  | @done A f =>
    have ha := he A (by simp)
    simpa [ha] using hr
  | @step Q g A B v w t hm hv _ ih =>
    have hl : LocalAgreement d M (join Q A B) y :=
      fun S hs => h S (Reach.step hm hs)
    have ha := he A hm.1
    have hb := he B hm.2.1
    have hz := h Q Reach.refl A B hm v (by rw [ha,hb]; exact hv)
    refine ih hl (by rw [joined_rows hm];exact hr) ?_
    intro C hc
    by_cases hu : C = A ∪ B
    · simp [storeProfile,hu,hz]
    · have hx := ((mem_join _ _ _ _).mp hc).resolve_left hu
      simpa [storeProfile,hu] using he C hx.1

/-- One reference output suffices. Only distance-reachable ordered pairs and
the restrictions of that output occur on the right side. -/
theorem alignment_iff_local {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    {t : List Event} (reference : Aligned d M P f t y) :
    StableAlignment d M P f y ↔ LocalAgreement d M P y := by
  refine ⟨stable_implies_local hM hP hf, ?_⟩
  intro h _ z hz
  exact local_forces_output h (final_rows hM hf reference) (recover_profile hM hP hf reference) hz

/-- Distinct hierarchies can produce unequal labelled alignments exactly
when both tests fail. Profile ties may also cause variation within a hierarchy. -/
theorem guide_and_alignment {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} {t : List Event} (hM : Progressive M) (hP : WellFormed P)
    (hf : Supported P f) (reference : Aligned d M P f t y) :
    DifferentGuides d M P f ↔ ¬ StrictRun d P t ∧ ¬ LocalAgreement d M P y := by
  rw [audit_iff_unique hP (guide_run reference), ← alignment_iff_local hM hP hf reference]
  constructor
  · rintro ⟨s,v,x,w,hx,hw,hs,ha⟩
    exact ⟨fun h => hs ((h s (guide_run hx)).trans (h v (guide_run hw)).symm),
      fun h => ha ((h s x hx).trans (h v w hw).symm)⟩
  · rintro ⟨hg,hv⟩
    unfold UniqueOutput at hg
    unfold StableAlignment at hv
    push Not at hg hv
    obtain ⟨s,hs,hd⟩ := hg
    obtain ⟨v,w,hw,hw'⟩ := hv
    by_cases hst : clades v = clades t
    · have hn : P.Nonempty := by
        cases reference with
        | done => simp
        | step hm _ _ => exact ⟨_,hm.1⟩
      obtain ⟨x,hx⟩ := align_trace hM hP hn hf s hs
      by_cases hxy : x = y
      · exact ⟨s,v,x,w,hx,hw,by rw [hst];exact hd,by rw [hxy];exact Ne.symm hw'⟩
      · exact ⟨s,t,x,y,hx,reference,hd,hxy⟩
    · exact ⟨v,t,w,y,hw,reference,hst,hw'⟩

end GuideTies
