module

public import EditRadius.OutsideCuts
public import EditRadius.Subscript

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 10** (`lem:erase`). Removing an isolated group from a shortest script saves at least its event count on a distant row. -/
theorem erase_span {W : Word} {A : Finset ℕ} {l m u z : List Event} {r a b : ℕ}
    (hs : legal W.length A 0 (l++m++u)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (ab : a ≤ b) (last : b ≤ finalSeg W r)
    (left : ∀ e ∈ l, seg W r e.pos + G r < a)
    (mid : ∀ e ∈ m, a ≤ seg W r e.pos ∧ seg W r e.pos ≤ b)
    (right : ∀ e ∈ u, b + G r < seg W r e.pos)
    (away : ∀ e ∈ z, seg W r e.pos + G r < a ∨ b + G r < seg W r e.pos)
    (opt : (l++m++u).length = lev W (write 0 W (l++m++u)))
    (size : (l++m++u).length ≤ r) (d : lev (write 0 W (l++m++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++u)) (write 0 W z) + m.length ≤
    lev (write 0 W (l++m++u)) (write 0 W z) := by
  obtain ⟨y,o⟩ := exterior hs hz sz ab last left mid right away
  obtain ⟨t⟩ := path_track ((lev_iff (write 0 W (l++m++u)) (write 0 W z) _).mp le_rfl)
  obtain ⟨h,h1,h2,hl⟩ := o.left_cut t size d
  obtain ⟨k,k1,k2,hr⟩ := o.right_cut t size d
  have hk := h2.trans (o.f.ab.trans k1)
  have kw := k2.trans o.f.jw
  have bound := o.f.replace t h1 h2 k1 k2 hl hr
  obtain ⟨pl,pm,pu⟩ := o.f.widen h1 h2 k1 k2
  rw [o.copy.slice h1 hk k2, shortest_middle hk kw pl pm pu opt] at bound
  have whole := output_three hk kw pl (m:=[]) (by trivial) pu
  rw [List.append_nil] at whole
  rw [whole]
  exact bound

end EditRadius
