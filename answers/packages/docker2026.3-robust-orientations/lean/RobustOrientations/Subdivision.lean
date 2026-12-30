module

public import RobustOrientations.Defs

@[expose] public section

namespace RobustOrientations

variable {V E : Type} (G : Graph V E) (n : ℕ)

@[simp] theorem vertex_zero (e : E) : vertex G n e 0 = Sum.inl (G.left e) := by
  simp [vertex]

@[simp] theorem vertex_end (e : E) : vertex G n e (n + 1) = Sum.inl (G.right e) := by
  simp [vertex]

@[simp] theorem vertex_inner (e : E) (j : Fin n) :
    vertex G n e (j.val + 1) = Sum.inr (e, j) := by
  simp [vertex, Nat.add_one_le_iff.mpr j.isLt]

theorem vertex_eq_inner (e f : E) (i : ℕ) (j : Fin n) :
    vertex G n e i = Sum.inr (f, j) ↔ e = f ∧ i = j.val + 1 := by
  constructor
  · intro h
    unfold vertex at h
    split at h
    · contradiction
    · split at h
      · have hp := Sum.inr.inj h
        have he := congrArg Prod.fst hp
        have hi := congrArg (fun p : E × Fin n => p.2.val) hp
        exact ⟨he, by dsimp at hi; omega⟩
      · contradiction
  · rintro ⟨rfl, rfl⟩
    exact vertex_inner G n e j

theorem vertex_eq_old (e : E) (i : ℕ) (hi : i ≤ n + 1) (v : V) :
    vertex G n e i = Sum.inl v ↔
      (i = 0 ∧ G.left e = v) ∨ (i = n + 1 ∧ G.right e = v) := by
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases hn : i ≤ n
    · simp [vertex, h0, hn, show i ≠ n + 1 by omega]
    · have he : i = n + 1 := by omega
      simp [he]

theorem left_eq_inner (p : SubEdge E n) (e : E) (j : Fin n) :
    (subdivide G n).left p = Sum.inr (e, j) ↔ p.1 = e ∧ p.2.val = j.val + 1 :=
  vertex_eq_inner G n p.1 e p.2.val j

theorem right_eq_inner (p : SubEdge E n) (e : E) (j : Fin n) :
    (subdivide G n).right p = Sum.inr (e, j) ↔ p.1 = e ∧ p.2.val = j.val := by
  simpa [subdivide] using vertex_eq_inner G n p.1 e (p.2.val + 1) j

theorem left_eq_old (p : SubEdge E n) (v : V) :
    (subdivide G n).left p = Sum.inl v ↔ p.2.val = 0 ∧ G.left p.1 = v := by
  have h := vertex_eq_old G n p.1 p.2.val (by omega) v
  simpa [subdivide, show p.2.val ≠ n + 1 by omega] using h

theorem right_eq_old (p : SubEdge E n) (v : V) :
    (subdivide G n).right p = Sum.inl v ↔ p.2.val = n ∧ G.right p.1 = v := by
  have h := vertex_eq_old G n p.1 (p.2.val + 1) (by omega) v
  simpa [subdivide] using h

/-- A degree-two interior vertex is neither source nor sink, so the path directions agree. -/
theorem bipolar_adjacent {b : SubEdge E n → Bool} {s t : V}
    (h : Bipolar (subdivide G n) b (Sum.inl s) (Sum.inl t)) (e : E) (j : Fin n) :
    b (e, j.castSucc) = b (e, j.succ) := by
  rcases h with ⟨_, _, _, hin, hout⟩
  cases hl : b (e, j.castSucc) <;> cases hr : b (e, j.succ)
  · rfl
  · obtain ⟨⟨f, i⟩, heq⟩ := hout (Sum.inr (e, j)) (by simp)
    cases hb : b (f, i)
    · have hp := (left_eq_inner G n (f, i) e j).mp (by simpa [Graph.tail, hb] using heq)
      have hi : i = j.succ := Fin.ext hp.2
      simp_all
    · have hp := (right_eq_inner G n (f, i) e j).mp (by simpa [Graph.tail, hb] using heq)
      have hi : i = j.castSucc := Fin.ext hp.2
      simp_all
  · obtain ⟨⟨f, i⟩, heq⟩ := hin (Sum.inr (e, j)) (by simp)
    cases hb : b (f, i)
    · have hp := (right_eq_inner G n (f, i) e j).mp (by simpa [Graph.head, hb] using heq)
      have hi : i = j.castSucc := Fin.ext hp.2
      simp_all
    · have hp := (left_eq_inner G n (f, i) e j).mp (by simpa [Graph.head, hb] using heq)
      have hi : i = j.succ := Fin.ext hp.2
      simp_all
  · rfl

theorem bipolar_coherent {b : SubEdge E n → Bool} {s t : V}
    (h : Bipolar (subdivide G n) b (Sum.inl s) (Sum.inl t)) :
    ∃ d : E → Bool, b = lift d n := by
  refine ⟨fun e => b (e, 0), ?_⟩
  funext p
  rcases p with ⟨e, i⟩
  change b (e, i) = b (e, 0)
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (bipolar_adjacent G n h e i).symm.trans ih

end RobustOrientations
