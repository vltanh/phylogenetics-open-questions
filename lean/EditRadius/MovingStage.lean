module

public import EditRadius.Stages

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure MovingStage (W : Word) (A : Finset ℕ) (r : ℕ) (z l : List Event)
    (m v : List Duo) (s t : Duo) (a b p : ℕ) : Prop where
  base : Stage W A r z l (m++v)
  moving : Motion W r z s t m a b p
  pos : 0 < m.length
  l1 : beforeBlock r s.1.pos l
  l2 : beforeBlock r s.2.pos l
  far : ∀ d ∈ v, t.1.pos + 6*H r < d.1.pos ∧ t.2.pos + 6*H r < d.2.pos

private theorem stage_bounds {W : Word} {A : Finset ℕ} {r : ℕ} {z l : List Event}
    {v : List Duo} (s : Stage W A r z l v) :
    ∀ e ∈ v, e.1.pos ≤ W.length ∧ e.2.pos ≤ W.length := by
  intro e he
  have left := (legal_iff.mp (legal_split.mp s.start).2.1).1 (ink e) (List.mem_map_of_mem he)
  have right := (legal_iff.mp (legal_split.mp s.goal).2.1).1 e.2 (List.mem_map_of_mem he)
  exact ⟨(Nat.le_add_right _ _).trans left.2.1, (Nat.le_add_right _ _).trans right.2.1⟩

theorem split_moving {W : Word} {A : Finset ℕ} {r : ℕ} {z l : List Event}
    {d : Duo} {v : List Duo} (s : Stage W A r z l (d::v)) (he : d.1.pos ≠ d.2.pos) :
    ∃ m u t a b p, d::v = m++u ∧ MovingStage W A r z l m u d t a b p := by
  have order : (d::v).Pairwise (fun e f => xcoord e ≤ xcoord f) :=
    s.ok.2.imp (fun h => h.1)
  obtain ⟨t, m, u, eq, run, sep⟩ := first_block (3*H r) order
  have base : Stage W A r z l (m++u) := eq ▸ s
  have sub := List.sublist_append_left m u
  have segs : fixedSegments W r m := fun e h => base.fix e (sub.subset h)
  obtain ⟨a, b, p, g⟩ := motion (coupled_sub base.ok sub) segs
    (fun e h => stage_bounds base e (sub.subset h)) run he
  refine ⟨m, u, t, a, b, p, eq, base, g, List.length_pos_of_mem run.ends.1, ?_, ?_, ?_⟩
  · intro e h
    have := (s.space e h d List.mem_cons_self he).1
    omega
  · intro e h
    have := (s.space e h d List.mem_cons_self he).2
    omega
  · intro e h
    have rel := (List.pairwise_append.mp base.ok.2).2.2 t run.ends.2.1 e h
    have := gap_coord rel
    have far := sep e h
    unfold xcoord at far
    omega

theorem MovingStage.suffix {W : Word} {A : Finset ℕ} {r a b p : ℕ} {z l : List Event}
    {s t : Duo} {m v : List Duo} (g : MovingStage W A r z l m v s t a b p)
    (w : List Event) (len : w.length = m.length)
    (early : ∀ e ∈ w, e.pos ≤ t.1.pos ∧ e.pos ≤ t.2.pos)
    (start : legal W.length A 0 (l++w++painted v))
    (goal : legal W.length A 0 (l++w++rights v)) :
    Stage W A r z (l++w) v := by
  have sub := List.sublist_append_right m v
  refine ⟨coupled_sub g.base.ok sub, fun d hd => g.base.fix d (sub.subset hd),
    start, goal, ?_, ?_⟩
  · intro e he d hd diff
    rcases List.mem_append.mp he with old | fresh
    · exact g.base.space e old d (sub.subset hd) diff
    · have bound := early e fresh
      have far := g.far d hd
      omega
  · simpa [len, Nat.add_assoc] using g.base.size

end EditRadius
