module

public import EditRadius.Box

@[expose] public noncomputable section

namespace EditRadius

open Finset

def Carve {X T : Word} {n : ℕ} (t : Track X T n) (L A R U : Word) :=
  ∃ x y h v k, x ≤ y ∧ y ≤ X.length ∧
    X.take x = L ++ copies U h ∧ X.drop y = copies U k ++ R ∧
    A = copies U h ++ sl X x y ++ copies U k ∧
    sl T (t.f x) (t.f y) = copies U v

/-- The cuts of `lem:box` split the box output into a middle word flanked by powers
of the period word. The corresponding row slice is another power of that word. -/
theorem carve_box {W : Word} {A : Finset ℕ} {r a b p i j n : ℕ} {l m u z : List Event}
    (g : Box W r a b p i j) (s : zone W A r i j l m u)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) (away : clearBox r i j z)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r)
    (t : Track (write 0 W (l++m++u)) (write 0 W z) n) :
    Carve t (part W 0 i l) (part W i j m) (part W j W.length u) (sl W a (a+p)) := by
  obtain ⟨h, k, v, ih, hh, kk, kj, zh, zk, row⟩ := zone_cuts g s hz sz away size hn t
  obtain ⟨order, bound, pre, mid, suff⟩ := s.bisect ih hh kk kj
  have hk := hh.trans (s.ab.trans kk)
  have ai : a ≤ i := (Nat.le_add_right _ _).trans g.lo
  have jb : j ≤ b := (Nat.le_add_right _ _).trans g.hi
  have first := period_span g.per.1 g.per.2.2 g.bound ai ih (hk.trans (kj.trans jb)) g.zl zh
  have last := period_span g.per.1 g.per.2.2 g.bound (ai.trans (ih.trans hk)) kj jb zk g.zr
  refine ⟨_, _, (h-i)/p, v, (j-k)/p, order, bound, ?_, ?_, ?_, row⟩
  · rw [pre, part_more (Nat.zero_le _) ih (hk.trans (kj.trans s.jw)) s.hl, first]
  · rw [suff, part_earlier kj s.jw le_rfl s.hu, last]
  · have im := (s.widen le_rfl s.ia kk kj).2.1
    have hm := (s.widen ih hh kk kj).2.1
    rw [mid, part_more (ih.trans hk) kj s.jw im, part_earlier ih hk (kj.trans s.jw) hm,
      first, last]

end EditRadius
