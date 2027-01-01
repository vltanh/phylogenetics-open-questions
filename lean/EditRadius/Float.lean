module

public import EditRadius.Charge
public import EditRadius.Relocate
public import EditRadius.Translated

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 13** (`lem:move`). Moving a periodic box cannot increase the cost on a row that avoids the source box. -/
theorem float_box {W : Word} {A : Finset ℕ} {r a b p i j k d : ℕ} {l m m' u z : List Event}
    (g : Box W r a b p i j) (s : zone W A r i j l m u)
    (g' : Box W r a b p k d) (s' : zone W A r k d l m' u)
    (len : j-i = d-k) (par : List.Forall₂ (parallelAt i k) m m')
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) (away : clearBox r i j z)
    (size : (l++m++u).length ≤ r) (dist : lev (write 0 W (l++m++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++m'++u)) (write 0 W z) ≤ lev (write 0 W (l++m++u)) (write 0 W z) := by
  obtain ⟨t⟩ := path_track ((lev_iff (write 0 W (l++m++u)) (write 0 W z) _).mp le_rfl)
  obtain ⟨c,hc⟩ := charge (carve_box g s hz sz away size dist t)
  have left : a ≤ i := le_trans (Nat.le_add_right _ _) g.lo
  have right : j ≤ b := le_trans (Nat.le_add_right _ _) g.hi
  have left' : a ≤ k := le_trans (Nat.le_add_right _ _) g'.lo
  have right' : d ≤ b := le_trans (Nat.le_add_right _ _) g'.hi
  have ij := (box_size g).1
  have kd := (box_size g').1
  have shift := relocate g.per.1 g.per.2.2 g.bound left ij right left' kd right'
    g.zl g.zr g'.zl g'.zr len s.hl s'.hl s.hu s'.hu c
  have eq := translated_piece g.per.1 g.per.2.2 g.bound left ij right left' kd right'
    g.zl g'.zl len par
  unfold replaceAt at shift
  rw [shift, eq] at hc
  have mlegal := (s'.widen le_rfl s'.ia s'.bj le_rfl).2.1
  rw [output_three kd s'.jw s'.hl mlegal s'.hu]
  have bound := keep_flanks (part W 0 k l) (part W d W.length u)
    (part W k d m') (copies (sl W a (a+p)) c)
  exact (lev_triangle _ _ _).trans ((Nat.add_le_add bound le_rfl).trans
    (by rw [Nat.add_comm]; exact hc))

end EditRadius
