module

public import ComparableLadder.Cherry

set_option autoImplicit false

@[expose] public section

namespace ComparableLadder.Net

/-- A single witness in the fourth condition suffices to test an oriented cherry. -/
theorem one_witness (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (c : ℕ) (hc : c ∈ W) :
    N.Oriented a b W ↔ Screen N.X N.displays a b W {c} := by
  constructor
  · intro h
    have f := genuine N H a b W h
    refine ⟨f.left,f.right,f.ne,f.nonempty,f.sub,f.not_left,f.not_right,f.all,
      f.W1,f.W2,f.W3,?_,f.W5⟩
    intro x hx y hy xw yw xa xb ya yb xy e n d hd
    obtain rfl := Finset.mem_singleton.mp hd
    exact f.W4 x hx y hy xw yw xa xb ya yb xy e n _ hc
  intro h
  obtain ⟨r,e⟩ := has_parent H h.right h.left h.ne.symm
  exact screened_oriented N H a b W h ⟨c,hc,Finset.mem_singleton_self c⟩ r e
    (screened_parent N H a b W h r e)

/-- The other parent's visibility set is read from the two labelled rows. -/
theorem selected_iff (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (ho : N.Oriented a b W) (c : ℕ) :
    c ∈ W ↔ Selected N.X N.displays a b c := by
  have f := genuine N H a b W ho
  constructor
  · intro hc
    refine ⟨f.sub hc,f.ne_left hc,f.ne_right hc,f.avoid hc,?_⟩
    intro x hx _ xb _ bad t
    obtain ⟨ha,r,p,q,F,e,rfl⟩ := ho
    exact bad (F.exchange H (edge_path e) ha f.ne hx xb (zone_iff.mp hc).2 t)
  rintro ⟨hm,_,nb,_,avoid⟩
  by_contra out
  obtain ⟨x,hx⟩ := f.nonempty
  exact avoid x (f.sub hx) (f.ne_left hx) (f.ne_right hx) (fun e => out (e ▸ hx))
    (f.avoid hx) (f.W1 x hx c hm out nb).1

end ComparableLadder.Net
