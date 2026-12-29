module

public import ReflectiveLevel.KernelDefs
public import ReflectiveLevel.Uniform

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}

lemma SameMask.symm (h : SameMask T i j a b) : SameMask T j i a b :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma SameMask.trans (h : SameMask T i j a b) (g : SameMask T j l a b) :
    SameMask T i l a b := ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

lemma SameMask.swap (wf : WellFormed T) (h : SameMask T i j a b) : SameMask T i j b a :=
  ⟨h.2.1,h.1,(wf.1 _ _ _).trans (h.2.2.trans (wf.1 _ _ _))⟩

lemma SameMask.forced (wf : WellFormed T) (dense : Dense T) (dt : DistinctTriple i a b)
    (du : DistinctTriple j a b) (h : Guard T a b i) (g : Guard T a b j) :
    SameMask T i j a b := by
  have p := mt (wf.1 _ _ _).mp h.1
  have q := mt (wf.1 _ _ _).mp h.2
  have r := mt (wf.1 _ _ _).mp g.1
  have s := mt (wf.1 _ _ _).mp g.2
  exact ⟨iff_of_false p r,iff_of_false q s,iff_of_true
    (((dense _ _ _ dt).resolve_left p).resolve_left q)
    (((dense _ _ _ du).resolve_left r).resolve_left s)⟩

lemma SameMask.exchange (w : WellFormed T) (h : SameMask T a b i c) :
    (T i a c ↔ T i b c) ∧ (T i c a ↔ T i c b) ∧ (T a c i ↔ T b c i) :=
  ⟨(w.1 _ _ _).trans (h.1.trans (w.1 _ _ _)),h.2.2,h.2.1⟩

lemma Above.self (w : WellFormed T) (i : X) : Above T i i :=
  fun _ h => (w.2 _ _ _ h).2.1 rfl

lemma Above.anti (cf : CherryFree T) (p : Above T x y) (q : Above T y x) : x = y := by
  by_contra ne
  obtain ⟨z,r⟩ := cf _ _ ne
  exact r.elim (p z) (q z)

lemma Above.force (d : Dense T)
    (p : Above T a b) (q : Above T a c) (dt : DistinctTriple a b c) : T b c a :=
  ((d _ _ _ dt).resolve_left (q _)).resolve_left (p _)

lemma Above.monotone (h : Reflective T) (le : Above T x y)
    (ay : a ≠ y) (by' : b ≠ y) (t : T x a b) : T y a b := by
  obtain ⟨_,_,N,g,_,rfl⟩ := h
  rw [display_eq g] at le t ⊢
  obtain ⟨dt,S,s,u,p,q,n⟩ := t
  refine ⟨⟨ay.symm,by'.symm,dt.2.2⟩,S,s,u,?_,q,n⟩
  by_contra no
  have xy : x ≠ y := fun e => no (e ▸ p)
  exact le a ⟨⟨dt.1,xy,ay⟩,S,s,u,p,q,no⟩

lemma Above.reverse (h : Reflective T) (le : Above T x y)
    (ax : a ≠ x) (bx : b ≠ x) (t : T a b y) : T a b x := by
  obtain ⟨_,_,N,g,_,rfl⟩ := h
  rw [display_eq g] at le t ⊢
  obtain ⟨dt,S,s,u,p,q,n⟩ := t
  refine ⟨⟨dt.1,ax,bx⟩,S,s,u,p,q,?_⟩
  intro hx
  have xy : x ≠ y := fun e => n (e ▸ hx)
  exact le a ⟨⟨ax.symm,xy,dt.2.1⟩,S,s,u,hx,p,n⟩

lemma Above.trans (h : Reflective T) (p : Above T x y) (q : Above T y z) : Above T x z := by
  intro a t
  by_cases ay : a = y
  · subst a
    exact q x ((h.data.2.1.1 _ _ _).mp t)
  by_cases zy : z = y
  · subst z
    exact p _ t
  exact q _ (Above.monotone h p ay zy t)

lemma link_order (h : Reflective T) (p : Path (Link T) x y) : Above T x y := by
  induction p with
  | refl => exact Above.self h.data.2.1 _
  | tail _ e ih => exact Above.trans h ih e.2.1

lemma Link.strict (cf : CherryFree T) (e : Link T x y) : ¬ Above T y x :=
  fun t => e.1 (Above.anti cf e.2.1 t)

lemma Close.combine {V : Type} {E S : V → V → Prop} {i j a b : V} (s : Sel E S)
    (p : Close S i j b) (q' : Close S i a b) : Close S j a b := by
  obtain ⟨u,p,q,n⟩ := p
  obtain ⟨v,e,f,m⟩ := q'
  rcases same_branch s p e with t|t
  · exact ⟨u,q,t.trans f,n⟩
  exact ⟨v,t.trans q,f,m⟩

lemma Guard.symm (h : Guard T i j l) : Guard T j i l := ⟨h.2,h.1⟩

lemma Guard.repeated (w : WellFormed T) (i j) : Guard T i i j :=
  ⟨fun h => (w.2 _ _ _ h).2.1 rfl,fun h => (w.2 _ _ _ h).2.1 rfl⟩

lemma Guard.close {V : Type} [Fintype V] {E S : V → V → Prop} {ρ : V} {L : X → V}
    (g : Real E ρ L) (s : Sel E S) (t : Guard (Shown E L) i j l) (il : i ≠ l) (jl : j ≠ l) :
    Close S (L i) (L j) (L l) := by
  by_cases eq : i = j
  · subst j
    exact ⟨_,.refl,.refl,fun p => g.incomparable il (path_sub s.sub p)⟩
  rcases resolution g s ⟨eq,il,jl⟩ with q|q|q
  · exact q
  · exact (t.1 ⟨⟨il,eq,jl.symm⟩,S,s,q⟩).elim
  exact (t.2 ⟨⟨jl,Ne.symm eq,il.symm⟩,S,s,q⟩).elim

lemma Guard.trans (h : Reflective T) (ij : Guard T i j l) (jk : Guard T j x l)
    (ni : i ≠ l) (nj : j ≠ l) (nx : x ≠ l) : Guard T i x l := by
  obtain ⟨_,_,N,g,_,rfl⟩ := h
  rw [display_eq g] at ij jk ⊢
  have key {S} (s : Sel N.Arc S) : Close S (N.label i) (N.label x) (N.label l) :=
    Close.combine s (Guard.close (graph g) s ij.symm nj ni) (Guard.close (graph g) s jk nj nx)
  constructor
  · rintro ⟨_,S,s,p⟩
    exact conflict s (key s) p
  rintro ⟨_,S,s,p⟩
  exact conflict s (key s).swap p

lemma Guard.mask (h : Reflective T) (p : Guard T i j a) (di : DistinctTriple i a b)
    (dj : DistinctTriple j a b) : SameMask T i j a b := by
  obtain ⟨_,_,N,g,_,rfl⟩ := h
  rw [display_eq g] at p ⊢
  have key {S} (s : Sel N.Arc S) := Guard.close (graph g) s p di.1 dj.1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> rintro ⟨_,S,s,q⟩
  · exact ⟨dj,S,s,q.replace_first s (key s)⟩
  · exact ⟨di,S,s,q.replace_first s (key s).swap⟩
  · exact ⟨⟨dj.2.1,dj.1,dj.2.2.symm⟩,S,s,Close.combine s (key s) q⟩
  · exact ⟨⟨di.2.1,di.1,di.2.2.symm⟩,S,s,Close.combine s (key s).swap q⟩
  · exact ⟨⟨dj.2.2,dj.1.symm,dj.2.1.symm⟩,S,s,q.replace_out s (key s)⟩
  exact ⟨⟨di.2.2,di.1.symm,di.2.1.symm⟩,S,s,q.replace_out s (key s).swap⟩

lemma SNTrivial.free [Fintype X] (t : SNTrivial T) (w : WellFormed T)
    (h : 3 ≤ Fintype.card X) : CherryFree T := by
  classical
  intro i j ne
  by_contra! no
  have sn : SNSet T {i,j} := by
    intro a b c p q _
    simp only [mem_insert,mem_singleton] at p q
    rcases p with rfl|rfl <;> rcases q with rfl|rfl
    · exact Guard.repeated w _ _
    · exact no c
    · exact (no c).symm
    exact Guard.repeated w _ _
  have e := t _ sn
  rw [card_pair ne] at e
  omega

end ReflectiveLevel
