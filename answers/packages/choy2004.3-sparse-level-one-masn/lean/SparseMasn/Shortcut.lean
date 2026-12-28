module

public import SparseMasn.Weights

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}


theorem Best.cross_bound (h : Best G H s) (cg : Closed G) (ch : Closed H)
    (ex : Exit G B u x) (er : Exit H C z r) :
    weight G B u x (fun a => s a r) + weight H C z r (fun c => s x c) ≤ s u z := by
  by_cases left : 0 < weight G B u x (fun a => s a r)
  · obtain ⟨a,sa,wa⟩ := weight_pos left
    rw [wa]
    by_cases right : 0 < weight H C z r (fun c => s x c)
    · obtain ⟨d,td,wd⟩ := weight_pos right
      rw [wd]
      obtain ⟨b,⟨t,p,f⟩,bx⟩ := sa
      obtain ⟨c,⟨q,k,g⟩,cr⟩ := td
      exact le_trans (Nat.add_le_add (h.mono (.refl _) cr.down) (h.mono bx.down (.refl _)))
        (le_trans (h.join cg ch f g.swap) (h.mono p.down k.down))
    · rw [Nat.eq_zero_of_not_pos right,Nat.add_zero]
      exact h.mono (sa.down cg) er.down
  · rw [Nat.eq_zero_of_not_pos left,Nat.zero_add]
    exact Finset.sup_le (fun _ k => h.mono ex.down ((mem_filter.mp k).2.down ch))

theorem Best.shortcut_le (h : Best G H s) (cg : Closed G) (ch : Closed H) :
    shortcut G B H C s u z ≤ s u z := by
  apply max_le
  · apply Finset.sup_le
    exact fun _ k => h.mono (mem_filter.mp k).2.down (.refl _)
  · apply max_le
    · apply Finset.sup_le
      exact fun _ k => h.mono (.refl _) (mem_filter.mp k).2.down
    · apply Finset.sup_le
      intro e he
      obtain ⟨a,b⟩ := mem_product.mp he
      exact h.cross_bound cg ch (mem_filter.mp a).2 (mem_filter.mp b).2

theorem Best.shortcut_ge (h : Best G H s) (cg : Closed G) (ch : Closed H)
    (lg : Linear G B) (lh : Linear H C) (p : Apart G B H C u z) :
    s u z ≤ shortcut G B H C s u z := by
  obtain ⟨T,⟨t,w,_⟩,e⟩ := h u z
  rw [e]
  by_cases ne : T = .empty
  · subst T;exact Nat.zero_le _
  by_cases l : Escapes G B u T
  · obtain ⟨x,k,m⟩ := l
    exact le_max_of_le_left (le_trans (h.le m w) (le_sup (f := fun x => s x z)
      (mem_filter.mpr ⟨mem_univ _,k⟩)))
  by_cases i : Escapes H C z T
  · obtain ⟨r,k,m⟩ := i
    exact le_max_of_le_right (le_max_of_le_left (le_trans (h.le t m)
      (le_sup (f := s u) (mem_filter.mpr ⟨mem_univ _,k⟩))))
  obtain ⟨a,b,c,d,X,Y,rfl,f,g,nx,ny,ta,tb,tc,td⟩ := p.forks t w ne l i
  rw [Tree.leafCount]
  rcases f.single lg with a'|b'
  · obtain ⟨x,r,sa,sd,xx,yy⟩ := crossed cg ch lg lh p f g ta tb tc td nx ny a'
    exact le_trans (Nat.add_le_add (h.le ta xx) (h.le yy td)) (shortcut_lower sa sd cg ch)
  · obtain ⟨x,r,sb,sc,yy,xx⟩ := crossed cg ch lg lh p f.swap g.swap tb ta td tc ny nx b'
    rw [Nat.add_comm]
    exact le_trans (Nat.add_le_add (h.le tb yy) (h.le xx tc)) (shortcut_lower sb sc cg ch)

theorem shortcut_exact (h : Best G H s) (cg : Closed G) (ch : Closed H)
    (lg : Linear G B) (lh : Linear H C) (p : Apart G B H C u z) :
    s u z = shortcut G B H C s u z :=
  le_antisymm (h.shortcut_ge cg ch lg lh p) (h.shortcut_le cg ch)

end SparseMasn
