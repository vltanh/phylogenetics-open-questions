module

public import EditRadius.Shift

@[expose] public noncomputable section

namespace EditRadius

open Finset

def clears (l : List Event) (v : List Duo) (r : ℕ) :=
  ∀ e ∈ l, ∀ d ∈ v, d.1.pos ≠ d.2.pos →
    e.pos + 6*H r < d.1.pos ∧ e.pos + 6*H r < d.2.pos

structure Stage (W : Word) (A : Finset ℕ) (r : ℕ) (z l : List Event) (v : List Duo) : Prop where
  ok : coupled W r z v
  fix : fixedSegments W r v
  start : legal W.length A 0 (l ++ painted v)
  goal : legal W.length A 0 (l ++ rights v)
  space : clears l v r
  size : l.length + v.length ≤ r

def stays (W : Word) (r : ℕ) (z l : List Event) (v : List Duo) :=
  lev (write 0 W (l ++ painted v)) (write 0 W z) ≤ r →
    lev (write 0 W (l ++ rights v)) (write 0 W z) ≤
    lev (write 0 W (l ++ painted v)) (write 0 W z)

theorem stage_fixed {W : Word} {A : Finset ℕ} {r : ℕ} {z l : List Event}
    {d : Duo} {v : List Duo} (s : Stage W A r z l (d::v)) (he : d.1.pos = d.2.pos) :
    Stage W A r z (l++[d.2]) v ∧
      (stays W r z (l++[d.2]) v → stays W r z l (d::v)) := by
  have read := (mark_flags (s.ok.1 d List.mem_cons_self).2).1
  have same : ink d = d.2 := by
    unfold ink repaint
    rw [he, read]
  have sub : v.Sublist (d::v) := .cons d (.refl _)
  refine ⟨⟨coupled_sub s.ok sub, fun e h => s.fix e (sub.subset h),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [painted, same] using s.start
  · simpa [rights] using s.goal
  · intro e he' f hf moved
    rcases List.mem_append.mp he' with h | h
    · exact s.space e h f (sub.subset hf) moved
    obtain rfl := List.mem_singleton.mp h
    rcases gap_coord ((List.pairwise_cons.mp s.ok.2).1 f hf) with far | eq
    · rwa [he] at far
    exact False.elim (moved (by omega))
  · have sz := s.size
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.length_cons] at sz
    omega
  · simp [stays, painted, same, rights]

end EditRadius
