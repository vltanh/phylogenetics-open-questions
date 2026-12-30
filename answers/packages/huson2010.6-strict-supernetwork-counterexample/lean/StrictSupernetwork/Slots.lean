module

public import StrictSupernetwork.RunDefs
public import StrictSupernetwork.Main

@[expose] public section

namespace StrictSupernetwork

variable {α : Type*} {p q r : Split α} {s : List (Split α)}

theorem same_refl (a : Split α) : SameSplit a a := .inl rfl

theorem SameSplit.symm (h : SameSplit p q) : SameSplit q p := by
  rcases h with rfl | rfl
  · exact same_refl _
  · exact .inr rfl

theorem SameSplit.trans (h : SameSplit p q) (k : SameSplit q r) : SameSplit p r := by
  rcases h with rfl | rfl
  · exact k
  · rcases k with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl

theorem SameSplit.internal (h : SameSplit p q) : Internal p ↔ Internal q := by
  rcases h with rfl | rfl
  · rfl
  · exact and_comm

theorem SameSplit.valid (h : SameSplit p q) (v : ValidSplit p) : ValidSplit q := by
  rcases h with rfl | rfl
  · exact v
  · exact ⟨v.2.1, v.1, v.2.2.symm⟩

theorem Contains.change (h : Contains s p) (k : SameSplit p q) : Contains s q := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, hr, k.symm.trans hp⟩

theorem Contains.index (h : Contains s p) : ∃ i, ∃ hi : i < s.length, SameSplit s[i] p := by
  obtain ⟨r, hr, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  exact ⟨i, hi, hp.symm⟩

variable [DecidableEq α] {U : Finset α} {P : List (InputTree α)} {m : Move α}

theorem SameSplit.dom (h : SameSplit p q) : support p = support q := by
  rcases h with rfl | rfl
  · rfl
  · exact Finset.union_comm _ _

theorem Occurs.change {T : InputTree α} (h : Occurs T p) (k : SameSplit p q) : Occurs T q := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, hr, k.symm.trans hp⟩

theorem Occurs.full {T : InputTree α} (h : Occurs T p) (ht : TreeEncoding T) :
    ValidSplit p ∧ FullOn T.taxa p := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨hp.symm.valid (ht.1 r hr).1, hp.dom.trans (ht.1 r hr).2⟩

theorem initial_within (hp : ValidProfile U P) (h : InitialEncoding P s) : Within U s := by
  intro p hm
  obtain ⟨T, hT, he⟩ := h.1 p hm
  obtain ⟨hv, hu⟩ := he.full (hp T hT).1
  exact ⟨hv, hu.subset.trans (hp T hT).2⟩

theorem Contains.bounds (h : Contains s p) (w : Within U s) :
    ValidSplit p ∧ support p ⊆ U := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨hp.symm.valid (w r hr).1, hp.dom.subset.trans (w r hr).2⟩

theorem LegalMove.inputs (h : LegalMove s m) :
    SameSplit (s[m.i]'h.1) m.p ∧ SameSplit (s[m.j]'h.2.1) m.q := by
  have a := h.2.2.2.1
  have b := h.2.2.2.2.1
  rw [List.getD_eq_getElem _ _ h.1] at a
  rw [List.getD_eq_getElem _ _ h.2.1] at b
  exact ⟨a,b⟩

theorem LegalMove.present (h : LegalMove s m) : Contains s m.p ∧ Contains s m.q :=
  ⟨⟨_,List.getElem_mem h.1,h.inputs.1.symm⟩,
   ⟨_,List.getElem_mem h.2.1,h.inputs.2.symm⟩⟩

theorem LegalMove.rule (h : LegalMove s m) :
    ValidSplit m.p ∧ ValidSplit m.q ∧ ValidSplit m.out1 ∧ ValidSplit m.out2 ∧
    RawZ m.p m.q ∧ SameSplit m.out1 (zFirst m.p m.q) ∧
    SameSplit m.out2 (zSecond m.p m.q) ∧
    (¬ SameSplit m.out1 m.p ∨ ¬ SameSplit m.out2 m.q) := h.2.2.2.2.2

theorem LegalMove.outcomes (h : LegalMove s m) :
    Contains (applyMove s m) (zFirst m.p m.q) ∧
    Contains (applyMove s m) (zSecond m.p m.q) := by
  obtain ⟨_,_,_,_,_,ha,hb,_⟩ := h.rule
  have hi : m.i < (applyMove s m).length := by simpa [applyMove] using h.1
  have hj : m.j < (applyMove s m).length := by simpa [applyMove] using h.2.1
  unfold applyMove at hi hj ⊢
  constructor
  · refine ⟨_,List.getElem_mem hi,?_⟩
    rw [List.getElem_set_ne h.2.2.1.symm, List.getElem_set_self]
    exact ha.symm
  · refine ⟨_,List.getElem_mem hj,?_⟩
    rw [List.getElem_set_self]
    exact hb.symm

theorem LegalMove.cases_after (h : LegalMove s m) (a : Contains (applyMove s m) p) :
    Contains s p ∨ SameSplit p (zFirst m.p m.q) ∨ SameSplit p (zSecond m.p m.q) := by
  obtain ⟨i, hi, he⟩ := a.index
  unfold applyMove at hi he
  rw [List.getElem_set, List.getElem_set] at he
  split at he
  · exact .inr (.inr (he.symm.trans h.rule.2.2.2.2.2.2.1))
  · split at he
    · exact .inr (.inl (he.symm.trans h.rule.2.2.2.2.2.1))
    · exact .inl ⟨_, List.getElem_mem _, he.symm⟩

theorem LegalMove.before (h : LegalMove s m) (a : Contains s p) :
    Contains (applyMove s m) p ∨ SameSplit p m.p ∨ SameSplit p m.q := by
  obtain ⟨i,hi,he⟩ := a.index
  by_cases hw : m.i = i
  · subst i
    exact .inr (.inl (he.symm.trans h.inputs.1))
  by_cases hx : m.j = i
  · subst i
    exact .inr (.inr (he.symm.trans h.inputs.2))
  have hi' : i < (applyMove s m).length := by simpa [applyMove] using hi
  unfold applyMove at hi' ⊢
  refine .inl ⟨_, List.getElem_mem hi', ?_⟩
  rw [List.getElem_set_ne hx, List.getElem_set_ne hw]
  exact he.symm

theorem LegalMove.bounded (h : LegalMove s m) (w : Within U s) :
    Within U (applyMove s m) := by
  have hp := (h.present.1.bounds w).2
  have hq := (h.present.2.bounds w).2
  obtain ⟨_,_,hv,hw,_,ha,hb,_⟩ := h.rule
  intro p hmem
  rcases h.cases_after ⟨_,hmem,same_refl p⟩ with e|e|e
  · exact e.bounds w
  · refine ⟨(ha.trans e.symm).valid hv, e.dom.subset.trans ?_⟩
    exact Finset.union_subset
      ((Finset.subset_union_left (s₁:=m.p.1) (s₂:=m.p.2)).trans hp)
      (Finset.union_subset (Finset.subset_union_right.trans hp) (Finset.subset_union_right.trans hq))
  · refine ⟨(hb.trans e.symm).valid hw, e.dom.subset.trans ?_⟩
    exact Finset.union_subset
      (Finset.union_subset (Finset.subset_union_left.trans hp) (Finset.subset_union_left.trans hq))
      (Finset.subset_union_right.trans hq)

theorem LegalMove.persists (h : LegalMove s m) (w : Within U s)
    (a : Contains s p) (hp : FullOn U p) : Contains (applyMove s m) p := by
  rcases h.before a with e|e|e
  · exact e
  · have k := h.outcomes.1
    rw [full_first_persists U _ _ (e.dom.symm.trans hp) (h.present.2.bounds w).2
      h.rule.2.2.2.2.1] at k
    exact k.change e.symm
  · have k := h.outcomes.2
    rw [full_second_persists U _ _ (h.present.1.bounds w).2 (e.dom.symm.trans hp)
      h.rule.2.2.2.2.1] at k
    exact k.change e.symm

theorem trace_persistence (U : Finset α) (s : List (Split α)) (ms : List (Move α))
    (w : Within U s) (h : ValidTrace s ms) : Within U (runTrace s ms) ∧
    ∀ p, Contains s p → FullOn U p → Contains (runTrace s ms) p := by
  induction ms generalizing s with
  | nil => exact ⟨w,fun _ a _ => a⟩
  | cons m ms ih =>
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨hw,ha⟩ := ih _ (h₁.bounded w) h₂
    exact ⟨hw,fun p a hp => ha p (h₁.persists w a hp) hp⟩

end StrictSupernetwork
