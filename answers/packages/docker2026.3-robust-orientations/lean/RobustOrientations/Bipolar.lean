module

public import RobustOrientations.Subdivision

@[expose] public section

namespace RobustOrientations

variable {V E : Type} (G : Graph V E) (n : ℕ) (d : E → Bool)

theorem exists_head_old (v : V) :
    (∃ p, (subdivide G n).head (lift d n) p = Sum.inl v) ↔ ∃ e, G.head d e = v := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.1, ?_⟩
    cases hd : d p.1
    · have h := (right_eq_old G n p v).mp (by simpa [Graph.head, lift, hd] using hp)
      simpa [Graph.head, hd] using h.2
    · have h := (left_eq_old G n p v).mp (by simpa [Graph.head, lift, hd] using hp)
      simpa [Graph.head, hd] using h.2
  · rintro ⟨e, he⟩
    cases hd : d e
    · refine ⟨(e, Fin.last n), ?_⟩
      have h : G.right e = v := by simpa [Graph.head, hd] using he
      simp [Graph.head, lift, hd, subdivide, h]
    · refine ⟨(e, 0), ?_⟩
      have h : G.left e = v := by simpa [Graph.head, hd] using he
      simp [Graph.head, lift, hd, subdivide, h]

theorem exists_tail_old (v : V) :
    (∃ p, (subdivide G n).tail (lift d n) p = Sum.inl v) ↔ ∃ e, G.tail d e = v := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.1, ?_⟩
    cases hd : d p.1
    · have h := (left_eq_old G n p v).mp (by simpa [Graph.tail, lift, hd] using hp)
      simpa [Graph.tail, hd] using h.2
    · have h := (right_eq_old G n p v).mp (by simpa [Graph.tail, lift, hd] using hp)
      simpa [Graph.tail, hd] using h.2
  · rintro ⟨e, he⟩
    cases hd : d e
    · refine ⟨(e, 0), ?_⟩
      have h : G.left e = v := by simpa [Graph.tail, hd] using he
      simp [Graph.tail, lift, hd, subdivide, h]
    · refine ⟨(e, Fin.last n), ?_⟩
      have h : G.right e = v := by simpa [Graph.tail, hd] using he
      simp [Graph.tail, lift, hd, subdivide, h]

theorem exists_head_inner (e : E) (j : Fin n) :
    ∃ p, (subdivide G n).head (lift d n) p = Sum.inr (e, j) := by
  cases hd : d e
  · exact ⟨(e, j.castSucc), by simp [Graph.head, lift, hd, subdivide]⟩
  · exact ⟨(e, j.succ), by simp [Graph.head, lift, hd, subdivide]⟩

theorem exists_tail_inner (e : E) (j : Fin n) :
    ∃ p, (subdivide G n).tail (lift d n) p = Sum.inr (e, j) := by
  cases hd : d e
  · exact ⟨(e, j.succ), by simp [Graph.tail, lift, hd, subdivide]⟩
  · exact ⟨(e, j.castSucc), by simp [Graph.tail, lift, hd, subdivide]⟩

/-- The designated source and sink are unchanged by a coherent subdivision. -/
theorem bipolar_lift_iff (s t : V) :
    Bipolar (subdivide G n) (lift d n) (Sum.inl s) (Sum.inl t) ↔ Bipolar G d s t := by
  constructor
  · rintro ⟨hne, hsource, hsink, hin, hout⟩
    refine ⟨fun h => hne (congrArg Sum.inl h), ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, hp⟩ := (exists_head_old G n d s).mpr ⟨e, he⟩
      exact hsource p hp
    · intro e he
      obtain ⟨p, hp⟩ := (exists_tail_old G n d t).mpr ⟨e, he⟩
      exact hsink p hp
    · intro v hv
      exact (exists_head_old G n d v).mp (hin (Sum.inl v) (by simpa using hv))
    · intro v hv
      exact (exists_tail_old G n d v).mp (hout (Sum.inl v) (by simpa using hv))
  · rintro ⟨hne, hsource, hsink, hin, hout⟩
    refine ⟨by simpa using hne, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨e, he⟩ := (exists_head_old G n d s).mp ⟨p, hp⟩
      exact hsource e he
    · intro p hp
      obtain ⟨e, he⟩ := (exists_tail_old G n d t).mp ⟨p, hp⟩
      exact hsink e he
    · intro v hv
      cases v with
      | inl v => exact (exists_head_old G n d v).mpr (hin v (by simpa using hv))
      | inr ej => exact exists_head_inner G n d ej.1 ej.2
    · intro v hv
      cases v with
      | inl v => exact (exists_tail_old G n d v).mpr (hout v (by simpa using hv))
      | inr ej => exact exists_tail_inner G n d ej.1 ej.2

end RobustOrientations
