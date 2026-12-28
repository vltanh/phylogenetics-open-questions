module

public import FoldingGap.Branches

@[expose] public section

namespace FoldingGap
open Relation

variable {V S : Type} {N : Graph V S} {x y z u v w : V} {A D : V → V → Prop} {a b c : S}

namespace Switching

theorem reaches (sw : Switching N A) (ok : Multi N) (v : V) :
    ReflTransGen A N.root v := by
  by_cases eq : v = N.root
  · subst v; exact .refl
  obtain ⟨p,e,_⟩ := sw.parent v eq
  exact (sw.reaches ok p).tail e
termination_by N.rank v
decreasing_by exact ok.increases _ _ (sw.use _ _ e)

theorem leaf (sw : Switching N A) (ok : Multi N) (path : ReflTransGen A (N.leaf a) x) :
    x = N.leaf a := by
  rcases path.cases_head with e|⟨u,e,_⟩
  · exact e.symm
  have := sw.use _ _ e
  simp [Arc,ok.leaf_children] at this

theorem complete (ok : Multi N) (sub : ∀ u v, D u v → Arc N u v)
    (single : ∀ u v w, D u w → D v w → u = v) :
    ∃ A, Switching N A ∧ (∀ u v, D u v → A u v) := by
  have pick (v : V) : ∃ p, v ≠ N.root → Arc N p v ∧ ∀ u, D u v → u = p := by
    by_cases h : ∃ p, D p v
    · obtain ⟨p,e⟩ := h
      exact ⟨p,fun _ => ⟨sub p v e,fun u r => single u p v r e⟩⟩
    by_cases eq : v = N.root
    · exact ⟨v,fun ne => (ne eq).elim⟩
    obtain ⟨p,e⟩ := ok.has_parent eq
    exact ⟨p,fun _ => ⟨e,fun u r => (h ⟨u,r⟩).elim⟩⟩
  choose p hp using pick
  let A (u v : V) := v ≠ N.root ∧ u = p v
  refine ⟨A,⟨fun u v h => h.2.symm ▸ (hp v h.1).1,
    fun v ne => ⟨p v,⟨ne,rfl⟩,fun _ h => h.2⟩⟩,?_⟩
  intro u v e
  have ne : v ≠ N.root := fun q => ok.no_parent u (q ▸ sub u v e)
  exact ⟨ne,(hp v ne).2 u e⟩

theorem ancestors (sw : Switching N A) (ok : Multi N) (p : ReflTransGen A u w)
    (q : ReflTransGen A v w) : ReflTransGen A u v ∨ ReflTransGen A v u := by
  induction p with
  | refl => exact .inr q
  | @tail i j path e ih =>
    cases q with
    | refl => exact .inl (path.tail e)
    | @tail k _ r g =>
      have ne : j ≠ N.root := fun h => ok.no_parent i (h ▸ sw.use i j e)
      have eq := (sw.parent _ ne).unique e g
      subst k
      exact ih r

theorem disjoint (sw : Switching N A) (ok : Multi N) (p : Branch A x y z) :
    ¬ ReflTransGen A y z := by
  rintro h
  obtain ⟨i,j,e,g,d,a,b⟩ := p
  have no (u v) (s : A x u) (t : A x v) (neq : u ≠ v) (r : ReflTransGen A u v) :
      False := by
    rcases r.cases_tail with m|⟨k,q,w⟩
    · exact neq m.symm
    have ne : v ≠ N.root := fun n => ok.no_parent x (n ▸ sw.use _ _ t)
    have eq := (sw.parent v ne).unique w t
    subst k
    exact (ok.increases _ _ (sw.use _ _ s)).not_ge (ok.ordered (Branch.map_path sw.use q))
  exact (sw.ancestors ok (a.trans h) b).elim (no _ _ e g d) (no _ _ g e d.symm)

end Switching

theorem shows_iff_subdivision (ok : Multi N) (a b c : S) :
    Shows N a b c ↔ Subdivision N a b c := by
  constructor
  · rintro ⟨d,z,F,t,i,j,k⟩
    obtain ⟨_,A,sw,iff⟩ := (side_iff_switching ok).mp t
    have p := (iff _).mp i
    have q := (iff _).mp j
    have n : ¬ReflTransGen A z (N.leaf c) := fun path => k ((iff _).mpr path)
    have m : ¬ReflTransGen A (N.leaf c) z := fun path => n (by rw [sw.leaf ok path])
    obtain ⟨x,_,u,v,e,g,ne,w,r⟩ :=
      Branch.split (sw.reaches ok z) (sw.reaches ok (N.leaf c)) n m
    obtain ⟨y,t,f⟩ := Branch.split p q
      (fun path => d.1 (ok.leaf_injective (sw.leaf ok path).symm))
      (fun path => d.1 (ok.leaf_injective (sw.leaf ok path)))
    exact Branch.prune ok sw d ⟨u,v,e,g,ne,w.trans t,r⟩ f
  · rintro ⟨d,D,x,y,e,g,p,q,_⟩
    obtain ⟨A,sw,sub⟩ := Switching.complete ok e g
    have top := Branch.map sub p
    have base := Branch.map sub q
    have ne : y ≠ N.root := by
      obtain ⟨u,_,arc,_,_,path,_⟩ := p
      have lt := (ok.increases _ _ (e _ _ arc)).trans_le (ok.ordered (Branch.map_path e path))
      intro eq
      rw [eq] at lt
      exact lt.not_ge (ok.ordered (ok.from_root x))
    exact ⟨d,y,ReflTransGen A y,(side_iff_switching ok).mpr ⟨ne,A,sw,fun _ => Iff.rfl⟩,
      base.left,base.right,sw.disjoint ok top⟩

end FoldingGap
