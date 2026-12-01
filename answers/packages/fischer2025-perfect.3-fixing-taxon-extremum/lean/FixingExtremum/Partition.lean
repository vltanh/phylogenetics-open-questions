module

public import FixingExtremum.Base

@[expose] public section

/-! Transversals factor as independent choices from disjoint blocks.
A failed cut on the vertex-deleted ground set forces all these choices
and one more member into each profile at the selected block. -/
namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

def PairwiseBlocks (P : Finset (Finset α)) :=
  ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C

noncomputable def sections (P : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact (P.biUnion id).powerset.filter (Transversal P)

@[simp] theorem mem_sections {P : Finset (Finset α)} {F : Finset α} :
    F ∈ sections P ↔ Transversal P F := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, h⟩
    intro x hx
    obtain ⟨B,hB,xb⟩ := h.2 x hx
    exact Finset.mem_biUnion.mpr ⟨B,hB,xb⟩

theorem transversal_avoids {P : Finset (Finset α)} {A F : Finset α}
    (sep : ∀ B ∈ P, Disjoint A B) (hf : Transversal P F) : Disjoint A F := by
  apply Finset.disjoint_left.mpr
  intro x xa xf
  obtain ⟨B,hB,xb⟩ := hf.2 _ xf
  exact Finset.disjoint_left.mp (sep _ hB) xa xb

theorem transversal_cons {P : Finset (Finset α)} {A F : Finset α}
    (sep : ∀ B ∈ P, Disjoint A B) :
    Transversal (insert A P) F ↔
      ∃ x ∈ A, ∃ t ∈ sections P, F = insert x t := by
  classical
  constructor
  · intro h
    obtain ⟨x, eq⟩ := Finset.card_eq_one.mp (h.1 A (Finset.mem_insert_self ..))
    have xa : x ∈ F ∩ A := eq ▸ Finset.mem_singleton_self _
    have ⟨xf, xa'⟩ := Finset.mem_inter.mp xa
    refine ⟨x, xa', F.erase x, mem_sections.mpr ⟨?_, ?_⟩, (Finset.insert_erase xf).symm⟩
    · intro B hb
      have xb : x ∉ B := Finset.disjoint_left.mp (sep B hb) xa'
      have : F.erase x ∩ B = F ∩ B := by
        ext y
        by_cases hy : y=x <;> simp_all
      rw [this]
      exact h.1 B (Finset.mem_insert_of_mem hb)
    · intro y hy
      obtain ⟨W,hw,yw⟩ := h.2 y (Finset.mem_of_mem_erase hy)
      rcases Finset.mem_insert.mp hw with rfl | hp
      · have yx : y ∈ ({x} : Finset α) := eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hy,yw⟩
        exact False.elim ((Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp yx))
      · exact ⟨W,hp,yw⟩
  · rintro ⟨x,xa,t,ht,rfl⟩
    have tr := mem_sections.mp ht
    have at' := transversal_avoids sep tr
    constructor
    · intro B hb
      rcases Finset.mem_insert.mp hb with rfl | hp
      · have hEq : insert x t ∩ B = {x} := by
          ext y
          simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
          exact ⟨fun ⟨hy,ya⟩ => hy.resolve_right (Finset.disjoint_left.mp at' ya),
            fun eq => ⟨Or.inl eq, eq ▸ xa⟩⟩
        simp [hEq]
      · have xb : x ∉ B := Finset.disjoint_left.mp (sep B hp) xa
        have : insert x t ∩ B = t ∩ B := by
          ext y
          by_cases hy : y=x <;> simp_all
        rw [this]
        exact tr.1 B hp
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | ht'
      · exact ⟨A, Finset.mem_insert_self .., xa⟩
      · obtain ⟨B,hB,yb⟩ := tr.2 y ht'
        exact ⟨B, Finset.mem_insert_of_mem hB, yb⟩

theorem card_sections (P : Finset (Finset α)) (pairwise : PairwiseBlocks P) :
    (sections P).card = ∏ B ∈ P, B.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have only : sections (∅ : Finset (Finset α)) = {∅} := by
      ext F
      simp only [mem_sections,Finset.mem_singleton]
      constructor
      · intro h
        exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using h.2 x hx)
      · rintro rfl
        simp [Transversal]
    simp [only]
  | @insert A P ha ih =>
    have sep : ∀ B ∈ P, Disjoint A B := fun B hb => pairwise A (by simp) B
      (Finset.mem_insert_of_mem hb) (fun eq => ha (eq ▸ hb))
    have small : PairwiseBlocks P := fun B hb C hc =>
      pairwise B (Finset.mem_insert_of_mem hb) C (Finset.mem_insert_of_mem hc)
    let f (p : α × Finset α) := insert p.1 p.2
    have image_eq : sections (insert A P) = (A ×ˢ sections P).image f := by
      ext F
      simp only [mem_sections, transversal_cons sep, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨x,hx,t,ht,rfl⟩
        exact ⟨(x,t), ⟨hx,ht⟩, rfl⟩
      · rintro ⟨⟨x,t⟩, ⟨hx,ht⟩, rfl⟩
        exact ⟨x,hx,t,ht,rfl⟩
    have inj : Set.InjOn f ↑(A ×ˢ sections P) := by
      rintro ⟨x,t⟩ hp ⟨y,s⟩ hq eq
      obtain ⟨xa, ht⟩ := Finset.mem_product.mp hp
      obtain ⟨ya, hs⟩ := Finset.mem_product.mp hq
      have disT := Finset.disjoint_left.mp (transversal_avoids sep (mem_sections.mp ht))
      have disS := Finset.disjoint_left.mp (transversal_avoids sep (mem_sections.mp hs))
      change insert x t = insert y s at eq
      have xy : x = y := (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self x t)).resolve_right (disS xa)
      subst y
      have same := congrArg (fun F : Finset α => F.erase x) eq
      simp only [Finset.erase_insert (disT xa), Finset.erase_insert (disS xa)] at same
      simp [same]
    rw [image_eq, Finset.card_image_of_injOn inj, Finset.card_product, ih small,
        Finset.prod_insert ha]

/-- Adding a new point to one block preserves the partition axioms. -/
theorem partition_enlarge {k : Nat} {X A P} (part : IsPartition (α := α) k X P)
    (ha : A ∈ P) {v : α} (vx : v ∉ X) :
    IsPartition k (insert v X) (insert (insert v A) (P.erase A)) := by
  classical
  obtain ⟨pk, nonempty, subset, pairwise, cover⟩ := part
  have fresh (B) (hb : B ∈ P) : v ∉ B := fun h => vx (subset B hb h)
  have new : insert v A ∉ P := fun h => fresh _ h (Finset.mem_insert_self ..)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => new (Finset.mem_of_mem_erase h))]
    exact (Finset.card_erase_add_one ha).trans pk
  · intro B hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.insert_nonempty ..
    · exact nonempty _ (Finset.mem_of_mem_erase hb)
  · intro B hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.insert_subset_insert _ (subset A ha)
    · exact (subset B (Finset.mem_of_mem_erase hb)).trans (Finset.subset_insert ..)
  · intro B hb C hc ne
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · contradiction
      · obtain ⟨ca, cp⟩ := Finset.mem_erase.mp hc
        exact Finset.disjoint_insert_left.mpr ⟨fresh C cp, pairwise A ha C cp ca.symm⟩
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · obtain ⟨ba,bp⟩ := Finset.mem_erase.mp hb
        exact (Finset.disjoint_insert_left.mpr ⟨fresh B bp,pairwise A ha B bp ba.symm⟩).symm
      · exact pairwise B (Finset.mem_of_mem_erase hb) C (Finset.mem_of_mem_erase hc) ne
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩
    obtain ⟨B,hb,xb⟩ := cover x hx
    by_cases eq : B=A
    · subst B
      exact ⟨_,Finset.mem_insert_self ..,Finset.mem_insert_of_mem xb⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,hb⟩), xb⟩

private theorem block_sep {k : Nat} {U : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) {A} (ha : A ∈ P) :
    ∀ B ∈ P.erase A, Disjoint A B := by
  intro B hb
  obtain ⟨ba,bp⟩ := Finset.mem_erase.mp hb
  exact part.2.2.2.1 A ha B bp ba.symm

theorem section_outside {k : Nat} {U A : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) (ha : A ∈ P) {t} (ht : t ∈ sections (P.erase A)) :
    t ⊆ U \ A := by
  have tr := mem_sections.mp ht
  have apart := Finset.disjoint_left.mp (transversal_avoids (block_sep part ha) tr)
  intro x hx
  obtain ⟨W,hw,xw⟩ := tr.2 x hx
  exact Finset.mem_sdiff.mpr ⟨part.2.2.1 W (Finset.mem_of_mem_erase hw) xw, fun h => apart h hx⟩

/-- Every choice from the other blocks is in each profile of the failed-cut block. -/
theorem sections_in_profile {k : Nat} {U A : Finset α} {v : α} {D P : Finset (Finset α)}
    (part : IsPartition k (U.erase v) P) (ha : A ∈ P)
    (allMissing : ∀ F, Transversal P F → F ∈ D) {x : α} (hx : x ∈ A) :
    sections (P.erase A) ⊆ profile U A D x := by
  intro t ht
  have h := section_outside part ha ht
  have tr := (transversal_cons (block_sep part ha)).2 ⟨x,hx,t,ht,rfl⟩
  rw [Finset.insert_erase ha] at tr
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (h hz)).1,
      (Finset.mem_sdiff.mp (h hz)).2⟩), allMissing _ tr⟩

/-- No cut remains after adding v to A, so a single common choice t₀
has an unmissing completion by v. -/
theorem missing_section {k : Nat} {U A : Finset α} {v : α} {D P : Finset (Finset α)}
    (part : IsPartition k (U.erase v) P) (ha : A ∈ P) (hv : v ∈ U)
    (cut : NoCut k U D) (allMissing : ∀ F, Transversal P F → F ∈ D) :
    ∃ t ∈ sections (P.erase A), insert v t ∉ D := by
  obtain ⟨F,tr,bad⟩ := cut _ (show IsPartition k U (insert (insert v A) (P.erase A)) by
    simpa [hv] using partition_enlarge part ha (Finset.notMem_erase v U))
  have sep : ∀ B ∈ P.erase A, Disjoint (insert v A) B := by
    intro B hb
    exact Finset.disjoint_insert_left.mpr ⟨
      (fun h => Finset.notMem_erase v U (part.2.2.1 B (Finset.mem_of_mem_erase hb) h)),
      block_sep part ha _ hb⟩
  obtain ⟨x,hx,t,ht,rfl⟩ := (transversal_cons sep).1 tr
  refine ⟨t,ht,?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact bad
  · have old := (transversal_cons (block_sep part ha)).2 ⟨x,hx,t,ht,rfl⟩
    rw [Finset.insert_erase ha] at old
    exact False.elim (bad (allMissing _ old))

/-- Stability replaces a point of t₀ rather than x. The new section
contains v and is different from every choice from the old blocks. -/
theorem extra_profile_member {k : Nat} {U A : Finset α} {v : α} {D P : Finset (Finset α)}
    (part : IsPartition k (U.erase v) P) (ha : A ∈ P) (hv : v ∈ U)
    (st : Stable U D) (allMissing : ∀ F, Transversal P F → F ∈ D)
    {t : Finset α} (ht : t ∈ sections (P.erase A)) (bad : insert v t ∉ D)
    {x : α} (hx : x ∈ A) :
    ∃ u ∈ t, insert v (t.erase u) ∈ profile U A D x := by
  have p := sections_in_profile part ha allMissing hx ht
  obtain ⟨outside,old⟩ := Finset.mem_filter.mp p
  have out := Finset.mem_powerset.mp outside
  have va : v ∉ A := fun h => Finset.notMem_erase v U (part.2.2.1 A ha h)
  have vx : v ≠ x := fun e => va (e ▸ hx)
  have vt : v ∉ t := fun h => Finset.notMem_erase v U
    (Finset.mem_sdiff.mp (section_outside part ha ht h)).1
  have xt : x ∉ t := fun h => (Finset.mem_sdiff.mp (out h)).2 hx
  obtain ⟨u, hu, new⟩ := st _ old v hv (by simp [vx,vt])
  have ux : u ≠ x := by
    rintro rfl
    exact bad (by simpa [xt] using new)
  have ut := (Finset.mem_insert.mp hu).resolve_left ux
  refine ⟨u,ut,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩⟩
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv,va⟩,
      (Finset.erase_subset ..).trans out⟩
  · simpa [Finset.erase_insert_of_ne ux.symm, Finset.insert_comm x v] using new

/-- The product lower bound for every profile, including its additional member. -/
theorem partition_profile_bound {k : Nat} {U A : Finset α} {v : α} {D P : Finset (Finset α)}
    (part : IsPartition k (U.erase v) P) (ha : A ∈ P) (hv : v ∈ U)
    (st : Stable U D) (cut : NoCut k U D)
    (allMissing : ∀ F, Transversal P F → F ∈ D) :
    ∀ x ∈ A, (∏ B ∈ P.erase A, B.card) + 1 ≤ (profile U A D x).card := by
  intro x hx
  obtain ⟨t,ht,bad⟩ := missing_section part ha hv cut allMissing
  obtain ⟨u,_,hnew⟩ := extra_profile_member part ha hv st allMissing ht bad hx
  have notOld : insert v (t.erase u) ∉ sections (P.erase A) := fun h =>
    Finset.notMem_erase v U ((Finset.mem_sdiff.mp (section_outside part ha h (Finset.mem_insert_self ..))).1)
  have lower := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨hnew,sections_in_profile part ha allMissing hx⟩)
  rw [Finset.card_insert_of_notMem notOld,card_sections] at lower
  · exact lower
  · exact fun B hb C hc => part.2.2.2.1 B (Finset.mem_of_mem_erase hb) C (Finset.mem_of_mem_erase hc)

/-- If the profiles on the distinguished block are equal, there are at
least two independent choices from the remaining blocks. For otherwise
enlarging the block of the exchanged element gives a second, incompatible
unmissing completion. -/
theorem equal_profiles_product_two {k : Nat} {U A : Finset α} {v : α} {D P : Finset (Finset α)}
    (part : IsPartition k (U.erase v) P) (ha : A ∈ P) (hv : v ∈ U)
    (st : Stable U D) (cut : NoCut k U D)
    (allMissing : ∀ F, Transversal P F → F ∈ D)
    (equal : ∀ x ∈ A, ∀ y ∈ A, profile U A D x = profile U A D y) :
    2 ≤ ∏ B ∈ P.erase A, B.card := by
  classical
  obtain ⟨t,ht,bad⟩ := missing_section part ha hv cut allMissing
  obtain ⟨x₀,xA⟩ := part.2.1 A ha
  obtain ⟨u,ut,extra⟩ := extra_profile_member part ha hv st allMissing ht bad xA
  obtain ⟨B,hB,uB⟩ := (mem_sections.mp ht).2 u ut
  have bp := Finset.mem_of_mem_erase hB
  obtain ⟨s,hs,bad'⟩ := missing_section part bp hv cut allMissing
  have fullTr := (transversal_cons (block_sep part bp)).2 ⟨u,uB,s,hs,rfl⟩
  rw [Finset.insert_erase bp] at fullTr
  have fullTr' : Transversal (insert A (P.erase A)) (insert u s) := by
    simpa [ha] using fullTr
  obtain ⟨x,hx,t',ht',eq⟩ := (transversal_cons (block_sep part ha)).1 fullTr'
  have card := card_sections (P.erase A) (fun B hb C hc =>
    part.2.2.2.1 B (Finset.mem_of_mem_erase hb) C (Finset.mem_of_mem_erase hc))
  by_contra low
  have one : (sections (P.erase A)).card = 1 := by
    have pos := Finset.card_pos.mpr (show (sections (P.erase A)).Nonempty from ⟨t,ht⟩)
    omega
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp one
  have same : t' = t := (Finset.mem_singleton.mp (hw ▸ ht')).trans
    (Finset.mem_singleton.mp (hw ▸ ht)).symm
  subst t'
  have us : u ∉ s := fun h => (Finset.mem_sdiff.mp (section_outside part bp hs h)).2 uB
  have xu : x ≠ u := fun e => (Finset.mem_sdiff.mp (section_outside part ha ht ut)).2 (e ▸ hx)
  have erase_eq := congrArg (fun F : Finset α => F.erase u) eq
  have s_eq : s = insert x (t.erase u) := by
    simpa only [Finset.erase_insert us, Finset.erase_insert_of_ne xu] using erase_eq
  have new := (Finset.mem_filter.mp (show insert v (t.erase u) ∈ profile U A D x from
    equal x₀ xA x hx ▸ extra)).2
  exact bad' (by simpa [s_eq, Finset.insert_comm x v] using new)

/-- A failed partition condition supplies a largest block and all
transversals are missing, with no need to provide a partition witness. -/
theorem largest_cut_block {k : Nat} {X : Finset α} {D : Finset (Finset α)}
    (pos : 0 < k) (failed : ¬NoCut k X D) :
    ∃ P A, IsPartition k X P ∧ A ∈ P ∧
      (∀ B ∈ P, B.card ≤ A.card) ∧ (∀ F, Transversal P F → F ∈ D) := by
  classical
  unfold NoCut at failed
  push Not at failed
  obtain ⟨P, part, all⟩ := failed
  have ne : P.Nonempty := Finset.card_pos.mp (part.1 ▸ pos)
  obtain ⟨A,hA,maxA⟩ := P.exists_max_image Finset.card ne
  exact ⟨P,A,part,hA,maxA,all⟩

end FixingExtremum
