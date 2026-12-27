module

public import ReflectiveLevel.Bypass

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {p q : List V}

def Step (p : List V) (u v : V) :=
  ∃ i : ℕ, p[i]? = some u ∧ p[i + 1]? = some v

def Segment (E : V → V → Prop) (x y : V) (p : List V) :=
  p.head? = some x ∧ p.reverse.head? = some y ∧ p.Nodup ∧ Part (Step p) E

lemma directed {x y : Fin s} {p : List (Fin s)} :
    DirectedPath N x y p ↔ Segment N.Arc x y p := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,fun _ _ h => h.elim fun _ q => d _ _ _ q.1 q.2⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,c,fun i _ _ u v => d ⟨i,u,v⟩⟩

lemma Step.mem (h : Step p u v) : v ∈ p := by
  obtain ⟨_,_,e⟩ := h
  exact List.mem_of_getElem? e

lemma Step.lift (h : Step p u v) : Step (x :: p) u v := by
  obtain ⟨i,f,g⟩ := h
  exact ⟨i+1,f,g⟩

lemma Step.cases (h : Step (x :: p) u v) :
    (x = u ∧ p.head? = some v) ∨ Step p u v := by
  obtain ⟨_|i,f,g⟩ := h
  · exact .inl ⟨Option.some.inj f,by cases p <;> exact g⟩
  exact .inr ⟨i,f,g⟩

lemma step_head (h : p.head? = some y) : Step (x :: p) x y :=
  ⟨0,rfl,by cases p <;> exact h⟩

lemma not_head (head : p.head? = some a) (n : p.Nodup) (step : Step p u v) : v ≠ a := by
  cases p with
  | nil => exact (List.not_mem_nil step.mem).elim
  | cons x l =>
    have eq := Option.some.inj head
    subst x
    obtain ⟨i,_,f⟩ := step
    rintro rfl
    exact (List.nodup_cons.mp n).1 (List.mem_of_getElem? (i:=i) f)

lemma step_one (h : p.Nodup) (d : Step p u v) (e : Step p w v) : u = w := by
  induction p with
  | nil => exact (List.not_mem_nil d.mem).elim
  | cons x l ih =>
    have aux {a} (head : l.head? = some v) (step : Step l a v) : False :=
      not_head head (List.nodup_cons.mp h).2 step rfl
    rcases d.cases with ⟨rfl,t⟩|f <;> rcases e.cases with ⟨q,s⟩|g
    · exact q
    · exact (aux t g).elim
    · exact (aux s f).elim
    exact ih (List.nodup_cons.mp h).2 f g

lemma Segment.path (h : Segment E a b p) : Path E a b := by
  induction p generalizing a with
  | nil => simp [Segment] at h
  | cons i l ih =>
    obtain ⟨e,f,g,r⟩ := h
    have eq := Option.some.inj e
    subst i
    cases l with
    | nil => simp at f;rw [f]
    | cons j l =>
      rw [List.head?_reverse,List.getLast?_cons_cons,← List.head?_reverse] at f
      exact .head (r (step_head (y:=j) rfl)) (ih ⟨rfl,f,(List.nodup_cons.mp g).2,
        fun _ _ p => r p.lift⟩)

lemma Segment.mono (h : Segment E a b p) (sub : Part E F) : Segment F a b p :=
  ⟨h.1,h.2.1,h.2.2.1,fun _ _ e => sub (h.2.2.2 e)⟩

lemma Segment.walk (h : Segment E a b p) (sub : Part (Step p) F) : Path F a b :=
  Segment.path ⟨h.1,h.2.1,h.2.2.1,sub⟩

lemma Segment.between (h : Segment E a b p) (t : z ∈ p) : Path E a z ∧ Path E z b := by
  induction p generalizing a with
  | nil => simp at t
  | cons i l ih =>
    have eq := Option.some.inj h.1
    subst i
    rcases List.mem_cons.mp t with rfl|q
    · exact ⟨.refl,h.path⟩
    obtain ⟨_,f,g,r⟩ := h
    cases l with
    | nil => simp at q
    | cons j l =>
      rw [List.head?_reverse,List.getLast?_cons_cons,← List.head?_reverse] at f
      obtain ⟨x,y⟩ := ih (a:=j) ⟨rfl,f,(List.nodup_cons.mp g).2,fun _ _ p => r p.lift⟩ q
      exact ⟨.head (r (step_head rfl)) x,y⟩

lemma segment_exists (d : Free E) (q : Path E a b) : ∃ p, Segment E a b p := by
  induction q using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[b],rfl,rfl,by simp,?_⟩
    rintro _ v ⟨i,_,f⟩
    simp at f
  | @head i j e _ ih =>
    obtain ⟨p,t⟩ := ih
    refine ⟨i::p,rfl,?_,List.nodup_cons.mpr ⟨fun z => dag_edge d e (t.between z).1,t.2.2.1⟩,?_⟩
    · rw [List.reverse_cons,List.head?_append,t.2.1];rfl
    intro x y step
    rcases step.cases with ⟨rfl,f⟩|r
    · rw [← Option.some.inj (t.1.symm.trans f)]
      exact e
    exact t.2.2.2 r

lemma Segment.no_parent (h : Segment E a b p) (e : Step p u v) (t : v = a) : False :=
  not_head h.1 h.2.2.1 e t

lemma Segment.branch (h : Segment E a b p) (s : Sel E S) (sub : Part (Step p) S)
    (t : Path S v b) : Path S v a ∨ v ∈ p := by
  have r := h.walk (F:=Step p) fun _ _ e => e
  clear h
  induction r with
  | refl => exact .inl t
  | @tail x y r e ih =>
    rcases t.cases_tail with rfl|⟨z,q,f⟩
    · exact .inr e.mem
    rw [s.one f (sub e)] at q
    exact ih q

lemma extend_step (sub : Part F E) (one : ∀ ⦃u v w⦄, F u v → F w v → u = w) :
    ∃ S, Sel E S ∧ Part F S := by
  let G := fun x y => E x y ∧ ((∃ z, F z y) → F x y)
  have g : ∀ ⦃u v⦄, E u v → ∃ z, G z v := by
    intro u v e
    by_cases h : ∃ z, F z v
    · obtain ⟨z,t⟩ := h
      exact ⟨z,sub t,fun _ => t⟩
    exact ⟨u,e,fun z => (h z).elim⟩
  obtain ⟨S,s,f⟩ := lift_sel (show Part G E from fun _ _ p => p.1) g
  refine ⟨S,s,?_⟩
  intro u v t
  obtain ⟨w,r⟩ := s.enter (sub t)
  rw [one t ((f r).2 ⟨u,t⟩)]
  exact r

lemma to_shown {i j l : X} (bin : Binary N) (h : Displays N i j l) :
    Shown N.Arc N.label i j l := by
  obtain ⟨dt,u,v,ne,p,q,r,t,hp,hq,hr,ht,pq,pr,qr,rt,pt,qt⟩ := h
  rw [directed] at hp hq hr ht
  let F := fun i j => Step p i j ∨ Step q i j ∨ Step r i j ∨ Step t i j
  have sub : Part F N.Arc := by
    rintro x y (a|b|c|d)
    · exact hp.2.2.2 a
    · exact hq.2.2.2 b
    · exact hr.2.2.2 c
    exact ht.2.2.2 d
  have one : ∀ ⦃x y w⦄, F x y → F w y → x = w := by
    rintro x y w (a|b|c|d) (e|f|g|k)
    · exact step_one hp.2.2.1 a e
    · exact (hp.no_parent a (pq _ a.mem f.mem)).elim
    · exact (hp.no_parent a (pr _ a.mem g.mem)).elim
    · exact (pt _ a.mem k.mem).elim
    · exact (hp.no_parent e (pq _ e.mem b.mem)).elim
    · exact step_one hq.2.2.1 b f
    · exact (hq.no_parent b (qr _ b.mem g.mem)).elim
    · exact (qt _ b.mem k.mem).elim
    · exact (hp.no_parent e (pr _ e.mem c.mem)).elim
    · exact (hq.no_parent f (qr _ f.mem c.mem)).elim
    · exact step_one hr.2.2.1 c g
    · exact (hr.no_parent c (rt _ c.mem k.mem)).elim
    · exact (pt _ e.mem d.mem).elim
    · exact (qt _ f.mem d.mem).elim
    · exact (hr.no_parent g (rt _ g.mem d.mem)).elim
    exact step_one ht.2.2.1 d k
  obtain ⟨S,s,f⟩ := extend_step sub one
  refine ⟨dt,S,s,v,hp.walk (fun _ _ e => f (.inl e)),
    hq.walk (fun _ _ e => f (.inr (.inl e))),?_⟩
  intro path
  rcases ht.branch s (fun _ _ e => f (.inr (.inr (.inr e)))) path with d|in_t
  · exact ne (dag_anti bin.2.2.2.1 hr.path (path_sub s.sub d))
  have in_p : v ∈ p := by
    have first := hp.1
    cases p <;> simp_all only [List.head?_cons,List.head?_nil,Option.some.injEq,
      reduceCtorEq,List.mem_cons,true_or]
  exact pt v in_p in_t

end ReflectiveLevel
