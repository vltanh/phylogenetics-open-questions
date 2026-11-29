import MissingSeparators.Matrix

namespace MissingSeparators

variable {q r : ℕ}

theorem piAdj_symm {X C : Type*} {M : X → C → Option Bool} {u v : C × Bool}
    (h : PIAdj M u v) : PIAdj M v u := by
  rcases h with ⟨hne, x, hu, hv⟩
  exact ⟨Ne.symm hne, x, hv, hu⟩

theorem adj_source_left (i : Fin q) :
    PIAdj (matrix q r) (coreVertex .source) (coreVertex (.left i)) := by
  exact ⟨by simp [coreVertex], .inl (i, .first),
    by simp [matrix, coreVertex, edgeStart, edgeEnd],
    by simp [matrix, coreVertex, edgeStart, edgeEnd]⟩

theorem adj_left_right (i : Fin q) :
    PIAdj (matrix q r) (coreVertex (.left i)) (coreVertex (.right i)) := by
  exact ⟨by simp [coreVertex], .inl (i, .middle),
    by simp [matrix, coreVertex, edgeStart, edgeEnd],
    by simp [matrix, coreVertex, edgeStart, edgeEnd]⟩

theorem adj_right_sink (i : Fin q) :
    PIAdj (matrix q r) (coreVertex (.right i)) (coreVertex .sink) := by
  exact ⟨by simp [coreVertex], .inl (i, .last),
    by simp [matrix, coreVertex, edgeStart, edgeEnd],
    by simp [matrix, coreVertex, edgeStart, edgeEnd]⟩

theorem adj_source_marker (hq : 0 < q) (j : Fin r) :
    PIAdj (matrix q r) (coreVertex .source) (markerZero j) := by
  exact ⟨by simp [coreVertex, markerZero], .inl (⟨0, hq⟩, .first),
    by simp [matrix, coreVertex, edgeStart, edgeEnd], by simp [matrix, markerZero]⟩

theorem adj_marker_sink (hq : 0 < q) (j : Fin r) :
    PIAdj (matrix q r) (markerZero j) (coreVertex .sink) := by
  exact ⟨by simp [coreVertex, markerZero], .inl (⟨0, hq⟩, .last),
    by simp [matrix, markerZero], by simp [matrix, coreVertex, edgeStart, edgeEnd]⟩

theorem source_neighbors (v : Vertex q r)
    (h : PIAdj (matrix q r) (coreVertex .source) v) :
    (∃ i : Fin q, v = coreVertex (.left i)) ∨ ∃ j : Fin r, v = markerZero j := by
  rcases h with ⟨hne, x, hu, hv⟩
  rcases x with ⟨i, p⟩ | z
  · cases p with
    | first =>
      rcases (edge_row_observes (i, Phase.first) v).mp hv with h | h | h
      · have he : v = coreVertex (.source : Core q) := by simpa [edgeStart] using h
        subst v
        exact False.elim (hne rfl)
      · exact Or.inl ⟨i, by simpa [edgeEnd] using h⟩
      · exact Or.inr h
    | middle => simp [matrix, coreVertex, edgeStart, edgeEnd] at hu
    | last => simp [matrix, coreVertex, edgeStart, edgeEnd] at hu
  · simp [matrix, coreVertex] at hu

theorem left_neighbors (i : Fin q) (v : Vertex q r)
    (h : PIAdj (matrix q r) (coreVertex (.left i)) v) :
    v = coreVertex .source ∨ v = coreVertex (.right i) ∨
      ∃ j : Fin r, v = markerZero j := by
  rcases h with ⟨hne, x, hu, hv⟩
  rcases x with ⟨k, p⟩ | z
  · by_cases hk : k = i
    · subst k
      cases p with
      | first =>
        rcases (edge_row_observes (i, Phase.first) v).mp hv with h | h | h
        · exact Or.inl (by simpa [edgeStart] using h)
        · have he : v = coreVertex (.left i) := by simpa [edgeEnd] using h
          subst v
          exact False.elim (hne rfl)
        · exact Or.inr (Or.inr h)
      | middle =>
        rcases (edge_row_observes (i, Phase.middle) v).mp hv with h | h | h
        · have he : v = coreVertex (.left i) := by simpa [edgeStart] using h
          subst v
          exact False.elim (hne rfl)
        · exact Or.inr (Or.inl (by simpa [edgeEnd] using h))
        · exact Or.inr (Or.inr h)
      | last => simp [matrix, coreVertex, edgeStart, edgeEnd] at hu
    · cases p <;> simp [matrix, coreVertex, edgeStart, edgeEnd, hk, Ne.symm hk] at hu
  · simp [matrix, coreVertex] at hu

theorem AvoidWalk.end_not_mem {V : Type*} {R : V → V → Prop} {S : Finset V}
    {u v : V} (h : AvoidWalk R S u v) : v ∉ S := by
  cases h with
  | refl _ hv => exact hv
  | append _ _ hv => exact hv

theorem AvoidWalk.preserves {V : Type*} {R : V → V → Prop} {S : Finset V}
    (P : V → Prop)
    (hs : ∀ u v, P u → R u v → u ∉ S → v ∉ S → P v)
    {u v : V} (h : AvoidWalk R S u v) (hu : P u) : P v := by
  induction h with
  | refl _ _ => exact hu
  | append path hedge hout ih => exact hs _ _ ih hedge path.end_not_mem hout

theorem separates_iff (hq : 0 < q) (S : Finset (Vertex q r)) :
    Separates q r S ↔
      coreVertex .source ∉ S ∧ coreVertex .sink ∉ S ∧
      (∀ j : Fin r, markerZero j ∈ S) ∧
      (∀ i : Fin q, coreVertex (.left i) ∈ S ∨ coreVertex (.right i) ∈ S) := by
  constructor
  · rintro ⟨hs, ht, hn⟩
    refine ⟨hs, ht, ?_, ?_⟩
    · intro j
      by_contra hj
      exact hn (((AvoidWalk.refl _ hs).append (adj_source_marker hq j) hj).append
        (adj_marker_sink hq j) ht)
    · intro i
      by_contra hi
      have ha : coreVertex (.left i) ∉ S := fun h => hi (Or.inl h)
      have hb : coreVertex (.right i) ∉ S := fun h => hi (Or.inr h)
      exact hn ((((AvoidWalk.refl _ hs).append (adj_source_left i) ha).append
        (adj_left_right i) hb).append (adj_right_sink i) ht)
  · rintro ⟨hs, ht, hz, hh⟩
    refine ⟨hs, ht, ?_⟩
    let P : Vertex q r → Prop := fun v =>
      v = coreVertex .source ∨ ∃ i : Fin q, v = coreVertex (.left i)
    have closed : ∀ u v, P u → PIAdj (matrix q r) u v → u ∉ S → v ∉ S → P v := by
      intro u v hu hadj hout vout
      rcases hu with hu | ⟨i, hu⟩
      · subst u
        rcases source_neighbors v hadj with h | ⟨j, hv⟩
        · exact Or.inr h
        · exact False.elim (vout (hv.symm ▸ hz j))
      · subst u
        rcases left_neighbors i v hadj with hv | hv | ⟨j, hv⟩
        · exact Or.inl hv
        · rcases hh i with ha | hb
          · exact False.elim (hout ha)
          · exact False.elim (vout (hv.symm ▸ hb))
        · exact False.elim (vout (hv.symm ▸ hz j))
    intro path
    have hp := path.preserves P closed (Or.inl rfl)
    rcases hp with he | ⟨i, he⟩ <;> simp [coreVertex] at he

end MissingSeparators
