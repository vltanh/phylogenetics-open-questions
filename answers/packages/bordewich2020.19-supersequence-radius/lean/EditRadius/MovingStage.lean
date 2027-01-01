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

theorem split_moving {W : Word} {A : Finset ℕ} {r : ℕ} {z l : List Event}
    {d : Duo} {v : List Duo} (s : Stage W A r z l (d::v)) (he : d.1.pos ≠ d.2.pos) :
    ∃ m u t a b p, d::v = m++u ∧ MovingStage W A r z l m u d t a b p := by
  sorry

theorem MovingStage.suffix {W : Word} {A : Finset ℕ} {r a b p : ℕ} {z l : List Event}
    {s t : Duo} {m v : List Duo} (g : MovingStage W A r z l m v s t a b p)
    (w : List Event) (len : w.length = m.length)
    (early : ∀ e ∈ w, e.pos ≤ t.1.pos ∧ e.pos ≤ t.2.pos)
    (start : legal W.length A 0 (l++w++painted v))
    (goal : legal W.length A 0 (l++w++rights v)) :
    Stage W A r z (l++w) v := by
  sorry

end EditRadius
