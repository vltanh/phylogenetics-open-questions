module

public import StrictSupernetwork.Slots

@[expose] public section

namespace StrictSupernetwork

variable {α : Type*} [DecidableEq α] {s : List (Split α)} {m : Move α}
  {p q : Split α} {U : Finset α}

theorem trace_append (s : List (Split α)) (as bs : List (Move α)) :
    runTrace s (as ++ bs) = runTrace (runTrace s as) bs ∧
    (ValidTrace s (as ++ bs) ↔ ValidTrace s as ∧ ValidTrace (runTrace s as) bs) := by
  induction as generalizing s with
  | nil => simp [runTrace, ValidTrace]
  | cons a as ih =>
    obtain ⟨r,t⟩ := ih (applyMove s a)
    simp only [List.cons_append,runTrace,ValidTrace,r,t,and_assoc,and_self]

theorem stationary_full (U : Finset α) (s : List (Split α))
    (h : ∀ p ∈ s, ValidSplit p ∧ FullOn U p) : AtRest s := by
  intro m hm
  obtain ⟨r,hr,ha⟩ := hm.present.1
  obtain ⟨t,ht,hb⟩ := hm.present.2
  have hp : FullOn U m.p := ha.dom.trans (h r hr).2
  have hq : FullOn U m.q := hb.dom.trans (h t ht).2
  obtain ⟨_,_,_,_,hz,h1,h2,hh⟩ := hm.rule
  rw [full_first_persists U _ _ hp hq.subset hz] at h1
  rw [full_second_persists U _ _ hp.subset hq hz] at h2
  exact hh.elim (fun e => e h1) (fun e => e h2)

theorem deficit_set (U : Finset α) (s : List (Split α)) (p : Split α)
    (i : ℕ) (hi : i < s.length) :
    deficit U (s.set i p) + (U.card - (support s[i]).card) =
    deficit U s + (U.card - (support p).card) := by
  unfold deficit
  let a := s.map (fun p => U.card - (support p).card)
  have ia : i < a.length := by simpa [a]
  have old := List.sum_set a i a[i]
  rw [List.set_getElem_self, ite_eq_left ia] at old
  have new := List.sum_set a i (U.card - (support p).card)
  rw [ite_eq_left ia] at new
  rw [List.map_set]
  have atI : a[i] = U.card - (support s[i]).card := List.getElem_map _
  change (a.set i _).sum + _ = a.sum + _
  omega

theorem Extension.subset (e : Extension p q) : support p ⊆ support q :=
  Finset.union_subset_union e.1 e.2

theorem Extension.eq_of_full (e : Extension p q)
    (v : ValidSplit q) (same : support q ⊆ support p) : p = q := by
  apply Prod.ext
  · apply Finset.Subset.antisymm e.1
    intro x hx
    rcases Finset.mem_union.mp (same (Finset.mem_union_left q.2 hx)) with h|h
    · exact h
    · exact False.elim (Finset.disjoint_left.mp v.2.2 hx (e.2 h))
  · apply Finset.Subset.antisymm e.2
    intro x hx
    rcases Finset.mem_union.mp (same (Finset.mem_union_right q.1 hx)) with h|h
    · exact False.elim (Finset.disjoint_left.mp v.2.2 (e.1 h) hx)
    · exact h

theorem Extension.changed (e : Extension p q) (v : ValidSplit q) (b : support q ⊆ U)
    {r : Split α} (eq : SameSplit r q) :
    U.card - (support r).card ≤ U.card - (support p).card ∧
    (¬ SameSplit r p → U.card - (support r).card < U.card - (support p).card) := by
  rw [eq.dom]
  have hq := Finset.card_le_card b
  have hp := Finset.card_le_card e.subset
  refine ⟨by omega, fun h => ?_⟩
  have lt : (support p).card < (support q).card := by
    by_contra! hc
    have he := e.eq_of_full v (Finset.eq_of_subset_of_card_le e.subset hc).symm.subset
    exact h (he.symm ▸ eq)
  omega

theorem first_extends (p q : Split α) : Extension p (zFirst p q) :=
  ⟨Finset.Subset.refl _, Finset.subset_union_left⟩

theorem second_extends (p q : Split α) : Extension q (zSecond p q) :=
  ⟨Finset.subset_union_right, Finset.Subset.refl _⟩

theorem move_progress (U : Finset α) (s : List (Split α)) (m : Move α)
    (w : Within U s) (h : LegalMove s m) : deficit U (applyMove s m) < deficit U s := by
  have w' := h.bounded w
  obtain ⟨hv,hb⟩ := h.outcomes.1.bounds w'
  obtain ⟨hx,hd⟩ := h.outcomes.2.bounds w'
  obtain ⟨_,_,_,_,_,ha,hc,hch⟩ := h.rule
  have e := (first_extends m.p m.q).changed hv hb ha
  have f := (second_extends m.p m.q).changed hx hd hc
  have a := deficit_set U s m.out1 m.i h.1
  have hj : m.j < (s.set m.i m.out1).length := by simpa using h.2.1
  have b := deficit_set U (s.set m.i m.out1) m.out2 m.j hj
  rw [h.inputs.1.dom] at a
  rw [List.getElem_set_ne h.2.2.1, h.inputs.2.dom] at b
  unfold applyMove
  rcases hch with h'|h'
  · have := e.2 h'
    omega
  · have := f.2 h'
    omega

theorem finish_after (U : Finset α) (s : List (Split α)) (w : Within U s) :
    ∃ ms, ValidTrace s ms ∧ AtRest (runTrace s ms) ∧
      ms.length + deficit U (runTrace s ms) ≤ deficit U s := by
  by_cases hs : AtRest s
  · exact ⟨[],trivial,hs,by simp [runTrace]⟩
  unfold AtRest at hs
  push Not at hs
  obtain ⟨m,hm⟩ := hs
  have dec := move_progress U s m w hm
  obtain ⟨ms,hm',ha,hb⟩ := finish_after U _ (hm.bounded w)
  exact ⟨m :: ms,⟨hm,hm'⟩,ha,by simp only [runTrace,List.length_cons]; omega⟩
termination_by deficit U s

theorem trace_bound (U : Finset α) (s : List (Split α)) (ms : List (Move α))
    (w : Within U s) (h : ValidTrace s ms) :
    ms.length + deficit U (runTrace s ms) ≤ deficit U s := by
  induction ms generalizing s with
  | nil => simp [runTrace]
  | cons m ms ih =>
    obtain ⟨hm,hms⟩ := h
    have dec := move_progress U s m w hm
    have tail := ih _ (hm.bounded w) hms
    simp only [runTrace,List.length_cons]
    omega

end StrictSupernetwork
