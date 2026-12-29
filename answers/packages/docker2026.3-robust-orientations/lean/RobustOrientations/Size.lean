module

public import RobustOrientations.Subdivision
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace RobustOrientations

variable {V E : Type} (G : Graph V E) (n : ℕ)

theorem vertex_injective (e : E) (hne : G.left e ≠ G.right e)
    {i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1)
    (h : vertex G n e i = vertex G n e j) : i = j := by
  by_cases hi0 : i = 0
  · subst i
    have hji := (vertex_eq_old G n e j hj (G.left e)).mp (by simpa using h.symm)
    rcases hji with ⟨hj0, _⟩ | ⟨_, he⟩
    · exact hj0.symm
    · exact False.elim (hne he.symm)
  · by_cases hin : i ≤ n
    · let ii : Fin n := ⟨i - 1, by omega⟩
      have hei : i = ii.val + 1 := by dsimp [ii]; omega
      have hvi := vertex_inner G n e ii
      rw [← hei] at hvi
      have hji := ((vertex_eq_inner G n e e j ii).mp (h.symm.trans hvi)).2
      exact hei.trans hji.symm
    · have hiend : i = n + 1 := by omega
      subst i
      have hji := (vertex_eq_old G n e j hj (G.right e)).mp (by simpa using h.symm)
      rcases hji with ⟨_, he⟩ | ⟨hjend, _⟩
      · exact False.elim (hne he)
      · exact hjend.symm

theorem subedge_has_inner (hn : 0 < n) (p : SubEdge E n) :
    ∃ j : Fin n, (subdivide G n).left p = Sum.inr (p.1, j) ∨
      (subdivide G n).right p = Sum.inr (p.1, j) := by
  by_cases hi : p.2.val = 0
  · exact ⟨⟨0, hn⟩, Or.inr ((right_eq_inner G n p p.1 ⟨0, hn⟩).mpr ⟨rfl, hi⟩)⟩
  · let j : Fin n := ⟨p.2.val - 1, by omega⟩
    refine ⟨j, Or.inl ?_⟩
    exact (left_eq_inner G n p p.1 j).mpr ⟨rfl, by dsimp [j]; omega⟩

/-- Subdivision preserves simplicity; edge indices do not introduce parallel edges. -/
theorem subdivide_simple (hG : G.Simple) : (subdivide G n).Simple := by
  constructor
  · intro p hp
    have hi := vertex_injective G n p.1 (hG.1 p.1)
      (i := p.2.val) (j := p.2.val + 1) (by omega) (by omega) hp
    omega
  · intro p q hpq
    by_cases hn : n = 0
    · subst n
      have hp : p.2 = 0 := Fin.ext (by omega)
      have hq : q.2 = 0 := Fin.ext (by omega)
      have he : p.1 = q.1 := by
        apply hG.2 p.1 q.1
        simpa [subdivide, hp, hq] using hpq
      exact Prod.ext he (hp.trans hq.symm)
    · have hnpos : 0 < n := by omega
      obtain ⟨j, hj⟩ := subedge_has_inner G n hnpos p
      have he : q.1 = p.1 := by
        rcases hpq with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rcases hj with hj | hj
          · exact ((left_eq_inner G n q p.1 j).mp (hl.symm.trans hj)).1
          · exact ((right_eq_inner G n q p.1 j).mp (hr.symm.trans hj)).1
        · rcases hj with hj | hj
          · exact ((right_eq_inner G n q p.1 j).mp (hl.symm.trans hj)).1
          · exact ((left_eq_inner G n q p.1 j).mp (hr.symm.trans hj)).1
      rcases hpq with ⟨hl, _⟩ | ⟨hl, hr⟩
      · have hi : p.2.val = q.2.val := vertex_injective G n p.1 (hG.1 p.1)
          (i := p.2.val) (j := q.2.val)
          (by omega) (by omega) (by simpa [subdivide, he] using hl)
        exact Prod.ext he.symm (Fin.ext hi)
      · have hi : p.2.val = q.2.val + 1 := vertex_injective G n p.1 (hG.1 p.1)
          (i := p.2.val) (j := q.2.val + 1)
          (by omega) (by omega) (by simpa [subdivide, he] using hl)
        have hj : p.2.val + 1 = q.2.val := vertex_injective G n p.1 (hG.1 p.1)
          (i := p.2.val + 1) (j := q.2.val)
          (by omega) (by omega) (by simpa [subdivide, he] using hr)
        omega

theorem vertex_count [Fintype V] [Fintype E] :
    Fintype.card (SubVertex V E n) = Fintype.card V + Fintype.card E * n := by
  simp [SubVertex]

theorem edge_count [Fintype E] :
    Fintype.card (SubEdge E n) = Fintype.card E * (n + 1) := by
  simp [SubEdge]

end RobustOrientations
