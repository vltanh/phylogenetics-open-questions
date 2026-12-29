module

public import SparseMasn.RegionsOfStates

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


theorem LocalFork.swap (e : LocalFork G B u a b) : LocalFork G B u b a := by
  obtain ⟨_,p,f⟩ := e
  exact ⟨_,p,f.swap⟩

theorem LocalFork.single (e : LocalFork G B u a b) (lin : Linear G B) :
    Sealed G B a ∨ Sealed G B b := by
  obtain ⟨_,p,f⟩ := e
  exact lin p.2 f

theorem LocalFork.access (e : LocalFork G B u a b) (co : Closed G) (k : a.1 ∉ B) :
    Local G B u a := by
  obtain ⟨_,p,f⟩ := e
  exact p.trans (.edge (co f).1 p.2 k)

theorem Side.exit (e : Side G B u x a) (co : Closed G) : Exit G B u x := by
  obtain ⟨_,⟨_,p,f⟩,w⟩ := e
  exact p.exit (w.edge p.2 (co f).2)

theorem Side.sealed (e : Side G B u x a) (lin : Linear G B) : Sealed G B a := by
  obtain ⟨_,p,k⟩ := e
  exact (p.single lin).resolve_right (fun bad => bad x k)

theorem Side.down (e : Side G B u x a) (co : Closed G) : Reaches G.Edge u a := by
  obtain ⟨_,⟨_,p,f⟩,_⟩ := e
  exact p.down.trans (.edge (co f).1)

theorem Sealed.local_label (e : Sealed G B u) (k : G.ReachesLabel u i) :
    LocalLabel G B u i := by
  obtain ⟨x,p,h⟩ := k
  apply p.induct (P := fun a => Sealed G B a → LocalLabel G B a i) _ _ e
  · exact fun s => ⟨x,.refl s.unmarked,h⟩
  · intro a b t ih s
    have l := s.child t
    exact (Local.edge t s.unmarked l.unmarked).label (ih l)

theorem Accepts.first_local (t : Accepts G u T) (ne : T ≠ .empty)
    (k : ¬Escapes G B u T) :
    (∃ i, T = .leaf i ∧ LocalLabel G B u i) ∨
    ∃ a b X Y, T = .join X Y ∧ LocalFork G B u a b ∧ X ≠ .empty ∧ Y ≠ .empty ∧
      Accepts G a X ∧ Accepts G b Y := by
  have open' : u.1 ∉ B := fun h => k ⟨u,⟨.refl _,h⟩,t⟩
  induction t with
  | empty => contradiction
  | literal e => exact .inl ⟨_,rfl,_,.refl open',e⟩
  | @descend a b T e h ih =>
    have no : ¬Escapes G B b T :=
      fun ⟨_,f,p⟩ => k ⟨_,f.edge open' e,p⟩
    have l := Local.edge e open' (show b.1 ∉ B from fun g => no ⟨b,⟨.refl _,g⟩,h⟩)
    rcases ih ne no l.2 with ⟨i,p,q⟩|⟨x,y,X,Y,w,⟨r,t,o⟩,p⟩
    · exact .inl ⟨i,p,l.label q⟩
    · exact .inr ⟨x,y,X,Y,w,⟨r,l.trans t,o⟩,p⟩
  | join f nt nu a b _ _ =>
    exact .inr ⟨_,_,_,_,rfl,⟨_,.refl open',.inl f⟩,nt,nu,a,b⟩
  | swapped f nt nu a b _ _ =>
    exact .inr ⟨_,_,_,_,rfl,⟨_,.refl open',.inr f⟩,nt,nu,a,b⟩

theorem Apart.forks (p : Apart G B H C u z) (t : Accepts G u T) (w : Accepts H z T)
    (ne : T ≠ .empty) (le : ¬Escapes G B u T) (re : ¬Escapes H C z T) :
    ∃ a b c d X Y, T = .join X Y ∧ LocalFork G B u a b ∧ LocalFork H C z c d ∧
      X ≠ .empty ∧ Y ≠ .empty ∧ Accepts G a X ∧ Accepts G b Y ∧
      Accepts H c X ∧ Accepts H d Y := by
  rcases t.first_local ne le with ⟨i,rfl,l⟩|⟨a,b,X,Y,rfl,f,nt,nu,h,k⟩
  · rcases w.first_local ne re with ⟨j,t,h⟩|⟨_,_,_,_,e,_⟩
    · cases t; exact (p _ l h).elim
    · contradiction
  · rcases w.first_local ne re with ⟨_,e,_⟩|⟨c,d,_,_,e,g,_,_,m,n⟩
    · contradiction
    · cases e; exact ⟨_,_,_,_,_,_,rfl,f,g,nt,nu,h,k,m,n⟩

theorem sealed_clash (cg : Closed G) (ch : Closed H) (p : Apart G B H C u z)
    (t : Accepts G u T) (w : Accepts H z T) (ne : T ≠ .empty)
    (l : Sealed G B u) (r : Sealed H C z) : False := by
  obtain ⟨_,m⟩ := Tree.has_of_pos (t.positive ne)
  exact p _ (l.local_label (t.has cg m)) (r.local_label (w.has ch m))

theorem sealed_escape (cg : Closed G) (ch : Closed H) (lin : Linear H C)
    (p : Apart G B H C u z) (t : Accepts G u T) (w : Accepts H z T)
    (ne : T ≠ .empty) (l : Sealed G B u) : Escapes H C z T := by
  by_contra bad
  obtain ⟨a,b,c,d,_,_,_,f,g,nt,nu,h,k,m,n⟩ :=
    p.forks t w ne (fun ⟨_,x,_⟩ => l _ x) bad
  have la : Sealed G B a := by
    obtain ⟨_,r,e⟩ := f
    exact (l.localBelow r).child (cg e).1
  have lb : Sealed G B b := by
    obtain ⟨_,r,e⟩ := f
    exact (l.localBelow r).child (cg e).2
  rcases g.single lin with u|u
  · exact sealed_clash cg ch
      (p.below_pair (f.access cg la.unmarked) (g.access ch u.unmarked)) h m nt la u
  · exact sealed_clash cg ch
      (p.below_pair (f.swap.access cg lb.unmarked) (g.swap.access ch u.unmarked)) k n nu lb u

theorem below_escape (cg : Closed G) (ch : Closed H) (lin : Linear H C)
    (p : Apart G B H C u z) (f : LocalFork G B u a b) (g : LocalFork H C z c d)
    (t : Accepts G a T) (w : Accepts H c T) (ne : T ≠ .empty) (l : Sealed G B a) :
    Escapes H C c T := by
  by_cases mk : c.1 ∈ C
  · exact ⟨c,⟨.refl _,mk⟩,w⟩
  exact sealed_escape cg ch lin
    (p.below_pair (f.access cg l.unmarked) (g.access ch mk)) t w ne l

theorem crossed (cg : Closed G) (ch : Closed H) (lg : Linear G B) (lh : Linear H C)
    (p : Apart G B H C u z) (f : LocalFork G B u a b) (g : LocalFork H C z c d)
    (ta : Accepts G a X) (tb : Accepts G b Y) (tc : Accepts H c X)
    (td : Accepts H d Y) (nx : X ≠ .empty) (ny : Y ≠ .empty) (l : Sealed G B a) :
    ∃ x r, Side G B u x a ∧ Side H C z r d ∧ Accepts H r X ∧ Accepts G x Y := by
  obtain ⟨r,er,wr⟩ := below_escape cg ch lh p f g ta tc nx l
  have s := (g.single lh).resolve_left (fun j => j _ er)
  obtain ⟨x,ex,wx⟩ := below_escape ch cg lg p.swap g.swap f.swap td tb ny s
  exact ⟨x,r,⟨b,f,ex⟩,⟨c,g.swap,er⟩,wr,wx⟩

end SparseMasn
