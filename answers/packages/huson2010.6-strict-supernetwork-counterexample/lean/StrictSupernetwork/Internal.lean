module

public import StrictSupernetwork.Termination

@[expose] public section

namespace StrictSupernetwork

variable {α : Type*} {p q : Split α} {s : List (Split α)} {m : Move α}

theorem crossing_internal (hq : ValidSplit q) (h : ¬ Compatible p q) : Internal p := by
  have aux (a : Finset α) (h1 : ¬ Disjoint a q.1) (h2 : ¬ Disjoint a q.2) :
      1 < a.card := by
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h1
    obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp h2
    exact Finset.one_lt_card.mpr ⟨x,hx,y,hy,Finset.disjoint_iff_ne.mp hq.2.2 _ hx' _ hy'⟩
  unfold Compatible at h
  push Not at h
  exact ⟨aux _ h.1 h.2.1,aux _ h.2.2.1 h.2.2.2⟩

variable [DecidableEq α] {U : Finset α} {P : List (InputTree α)}

theorem raw_internal (hp : ValidSplit p) (hq : ValidSplit q) (hz : RawZ p q) :
    (Internal (zFirst p q) ↔ Internal p) ∧
    (Internal (zSecond p q) ↔ Internal q) ∧
    (Internal q ∨ zFirst p q = p) ∧ (Internal p ∨ zSecond p q = q) := by
  obtain ⟨⟨x,hx⟩,_,⟨y,hy⟩,⟨z,hz⟩⟩ := hz
  obtain ⟨xa,xc⟩ := Finset.mem_inter.mp hx
  obtain ⟨yb,yc⟩ := Finset.mem_inter.mp hy
  obtain ⟨zb,zd⟩ := Finset.mem_inter.mp hz
  have bigB := Finset.one_lt_card.mpr ⟨y,yb,z,zb,Finset.disjoint_iff_ne.mp hq.2.2 _ yc _ zd⟩
  have bigC := Finset.one_lt_card.mpr ⟨x,xc,y,yc,Finset.disjoint_iff_ne.mp hp.2.2 _ xa _ yb⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨fun h => ⟨h.1,bigB⟩,fun h => ⟨h.1,bigB.trans_le
      (Finset.card_le_card Finset.subset_union_left)⟩⟩
  · exact ⟨fun h => ⟨bigC,h.2⟩,fun h => ⟨bigC.trans_le
      (Finset.card_le_card Finset.subset_union_right),h.2⟩⟩
  · by_cases h : 1 < q.2.card
    · exact .inl ⟨bigC,h⟩
    right
    refine Prod.ext rfl (Finset.union_eq_left.mpr ?_)
    intro u hu
    have he : u = z := by
      by_contra hn
      exact h (Finset.one_lt_card.mpr ⟨u,hu,z,zd,hn⟩)
    exact he.symm ▸ zb
  · by_cases h : 1 < p.1.card
    · exact .inl ⟨h,bigB⟩
    right
    refine Prod.ext (Finset.union_eq_right.mpr ?_) rfl
    intro u hu
    have he : u = x := by
      by_contra hn
      exact h (Finset.one_lt_card.mpr ⟨u,hu,x,xa,hn⟩)
    exact he.symm ▸ xc

theorem LegalMove.internal (h : LegalMove s m) :
    Internal m.p ∧ Internal m.q ∨
    ∀ p, Internal p → (Contains (applyMove s m) p ↔ Contains s p) := by
  by_cases both : Internal m.p ∧ Internal m.q
  · exact .inl both
  obtain ⟨vp,vq,_,_,hz,_,_,_⟩ := h.rule
  obtain ⟨i,j,k,l⟩ := raw_internal vp vq hz
  have a (hp : Internal m.p) : zFirst m.p m.q = m.p :=
    k.resolve_left (fun hq => both ⟨hp,hq⟩)
  have b (hq : Internal m.q) : zSecond m.p m.q = m.q :=
    l.resolve_left (fun hp => both ⟨hp,hq⟩)
  right
  intro p ip
  constructor
  · intro ha
    rcases h.cases_after ha with e|e|e
    · exact e
    · rw [a (i.mp (e.internal.mp ip))] at e
      exact h.present.1.change e.symm
    · rw [b (j.mp (e.internal.mp ip))] at e
      exact h.present.2.change e.symm
  · intro ha
    rcases h.before ha with e|e|e
    · exact e
    · have w := h.outcomes.1
      rw [a (e.internal.mp ip)] at w
      exact w.change e.symm
    · have w := h.outcomes.2
      rw [b (e.internal.mp ip)] at w
      exact w.change e.symm

theorem small_full (h : U.card ≤ 4) (v : ValidSplit p) (w : support p ⊆ U)
    (i : Internal p) : FullOn U p := by
  apply Finset.eq_of_subset_of_card_le w
  rw [support,Finset.card_union_of_disjoint v.2.2]
  exact h.trans (Nat.add_le_add i.1 i.2)

theorem small_internal_static (U : Finset α) (s : List (Split α)) (ms : List (Move α))
    (hu : U.card ≤ 4) (w : Within U s) (h : ValidTrace s ms) (p : Split α) (i : Internal p) :
    Contains (runTrace s ms) p ↔ Contains s p := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hm,hms⟩ := h
    rw [runTrace,ih _ (hm.bounded w) hms]
    rcases hm.internal with ⟨ip,iq⟩|e
    · obtain ⟨vp,bp⟩ := hm.present.1.bounds w
      obtain ⟨vq,bq⟩ := hm.present.2.bounds w
      obtain ⟨_,_,_,_,hz,h1,h2,hch⟩ := hm.rule
      rw [full_first_persists U _ _ (small_full hu vp bp ip) bq hz] at h1
      rw [full_second_persists U _ _ bp (small_full hu vq bq iq) hz] at h2
      exact False.elim (hch.elim (fun e => e h1) (fun e => e h2))
    · exact e p i

theorem internal_output (ho : OutputOccurs U s p) (i : Internal p) : Contains s p ∧ FullOn U p := by
  rcases ho with ⟨r,hr,hf,he⟩|⟨r,hr,he⟩
  · exact ⟨⟨r,hr,he⟩,he.dom.trans hf⟩
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
    have hi := (he.internal.mp i).1
    simp at hi

theorem four_taxa (U : Finset α) (P : List (InputTree α)) (s : List (Split α))
    (ms : List (Move α)) (hu : U.card ≤ 4) (ht : ValidProfile U P)
    (hs : InitialEncoding P s) (hm : ValidTrace s ms)
    (p q : Split α) (vq : ValidSplit q)
    (hp : OutputOccurs U (runTrace s ms) p) (fq : FullOn U q)
    (hq : Unanimous P q) : Compatible p q := by
  by_contra bad
  have ip := crossing_internal vq bad
  obtain ⟨h,fp⟩ := internal_output hp ip
  have hw := initial_within ht hs
  obtain ⟨a,ha,he⟩ := (small_internal_static U s ms hu hw hm p ip).mp h
  obtain ⟨T,hT,hp⟩ := hs.1 a ha
  have hp' := hp.change he.symm
  have ht' := (ht T hT).1
  have same : T.taxa = U := (hp'.full ht').2.symm.trans fp
  have heq : restrict q T.taxa = q := by
    rw [same,← fq]
    exact Prod.ext (Finset.inter_eq_left.mpr Finset.subset_union_left)
      (Finset.inter_eq_left.mpr Finset.subset_union_right)
  have rel : Relevant T q := by
    change (restrict q T.taxa).1.Nonempty ∧ (restrict q T.taxa).2.Nonempty
    rw [heq]
    exact ⟨vq.1,vq.2.1⟩
  have occ := hq T hT rel
  rw [heq] at occ
  exact bad (tree_encoding_compatible_occurrences T ht' p q hp' occ)

end StrictSupernetwork
