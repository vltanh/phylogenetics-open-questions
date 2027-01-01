module

public import EditRadius.Saving
public import EditRadius.Boundary
public import EditRadius.PeriodSpan

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Box (W : Word) (r a b p i j : ℕ) : Prop where
  per : p ∈ shortPeriods W r a b
  least : p = sInf (shortPeriods W r a b)
  bound : b ≤ W.length
  lo : a+D r ≤ i
  wide : i+H r ≤ j-H r
  hi : j+D r ≤ b
  zl : (i-a)%p = 0
  zr : (j-a)%p = 0

abbrev zone (W : Word) (A : Finset ℕ) (r i j : ℕ) (l m u : List Event) :=
  Fences W A l m u i (i+H r) (j-H r) j

def clearBox (r i j : ℕ) (z : List Event) :=
  ∀ e ∈ z, e.pos < i-D r ∨ j+D r ≤ e.pos

theorem box_size {W : Word} {r a b p i j : ℕ} (g : Box W r a b p i j) :
    i ≤ j ∧ j ≤ W.length ∧ a+p ≤ W.length ∧ H r ≤ j := by
  have := g.lo
  have := g.wide
  have := g.hi
  have := g.bound
  have := g.per.2.1
  omega

theorem zone_cuts {W : Word} {A : Finset ℕ} {r a b p i j n : ℕ} {l m u z : List Event}
    (g : Box W r a b p i j) (s : zone W A r i j l m u)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) (away : clearBox r i j z)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r)
    (t : Track (write 0 W (l++m++u)) (write 0 W z) n) :
    ∃ h k v, i ≤ h ∧ h ≤ i+H r ∧ j-H r ≤ k ∧ k ≤ j ∧
      (h-a)%p = 0 ∧ (k-a)%p = 0 ∧
      sl (write 0 W z) (t.f (spot W i l h)) (t.f (spot W (j-H r) (l++m) k)) =
        copies (sl W a (a+p)) v := by
  obtain ⟨ij,jw,_,hh⟩ := box_size g
  have lo := g.lo
  have hi := g.hi
  have hw := g.bound
  have w := g.wide
  have low : i-D r ≤ j+D r := by omega
  obtain ⟨y,st,dy,yb,_,_⟩ := clear_copy low (hi.trans hw) hz away
  have yy : i-D r ≤ y+2*r ∧ y ≤ i-D r+2*r := ⟨by omega,by omega⟩
  obtain ⟨left,right⟩ := s.copies
  obtain ⟨displ,dispr⟩ := s.displacements size
  have jj := Nat.sub_add_cancel hh
  have sr : Stretch W (write 0 W (l++m++u)) (j-H r) (j-H r + H r)
      (spot W (j-H r) (l++m) (j-H r)) := by rwa [jj]
  obtain ⟨h,u',h1,h2,u1,u2,_,_,zh,zu,leftEq⟩ :=
    t.phase_cut hn left st displ yy (by omega) hi hw (by omega) (by omega) g.per g.least
  obtain ⟨k,v',k1,k2,v1,v2,_,_,zk,zv,rightEq⟩ :=
    t.phase_cut hn sr st dispr yy (by omega) hi hw (by omega) (by omega) g.per g.least
  rw [jj] at k2
  have fleft : t.f (spot W i l h) = y+(u'-(i-D r)) := by simpa [spot] using leftEq
  have fright : t.f (spot W (j-H r) (l++m) k) = y+(v'-(i-D r)) := by
    simpa [spot] using rightEq
  obtain ⟨le,bd,_⟩ := s.bisect h1 h2 k1 k2
  have order := (t.between _ _ le bd).1
  rw [fleft,fright] at order
  have uv : u' ≤ v' := by omega
  refine ⟨h,k,(v'-u')/p,h1,h2,k1,k2,zh,zk,?_⟩
  rw [fleft,fright,st.slice u1 uv v2]
  exact period_span g.per.1 g.per.2.2 hw (by omega) uv (by omega) zu zv

end EditRadius
