module

public import ReflectiveLevel.Loose

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}
open Sum

noncomputable def put (L : X → V) (x i : X) : V ⊕ Bool := by
  classical
  exact if i = x then inr true else inl (L i)

lemma put_self (L : X → V) (x : X) : put L x x = inr true := by simp [put]

lemma put_ne (L : X → V) (h : i ≠ x) : put L x i = inl (L i) := by simp [put,h]

namespace Loose

variable (g : Loose E ρ L T x) {w : V}
include g

lemma real_put [Fintype V] (e : E w (L y)) (one : One (Inp E w)) :
    Real (Splice E w) (entry w ρ) (put L x) := by
  have q := g.start e
  refine ⟨frame_splice g.toFrame one q,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i = x
    · subst i;rw [put_self]
      exact .tail (split_lift q) ⟨rfl,rfl⟩
    rw [put_ne _ h]
    exact (entry_old _ _ _).trans (old_lift _ (g.route i h))
  · intro i
    by_cases h : i = x
    · subst i;rw [put_self]
      rintro (a|a) f <;> exact Bool.false_ne_true f.1.symm
    rw [put_ne _ h]
    exact fun _ t => g.leaf _ h _ (old_edge t).1
  · intro i
    by_cases h : i = x
    · subst i;rw [put_self]
      exact splice_pin one _
    rw [put_ne _ h]
    exact (splice_in _ _).1 (g.tip _ h)
  intro i j t
  by_cases a : i = x <;> by_cases b : j = x <;> simp [put,a,b] at t
  · exact a.trans b.symm
  exact g.inj _ _ a b t

lemma climbs (s : Sel E S) (e : E w (L y)) (ny : y ≠ x) (ni : i ≠ x) (yi : y ≠ i)
    {v : V} (p : Path S v (L y)) (q : Path S v (L i)) : Path S v w := by
  rcases p.cases_tail with eq|⟨u,t,f⟩
  · subst v
    rcases q.cases_head with ne|⟨z,d,_⟩
    · exact (yi (g.inj _ _ ny ni ne)).elim
    exact (g.leaf _ ny _ (s.sub d)).elim
  exact g.tip y ny (s.sub f) e ▸ t

lemma old_put (w : V) (ni : i ≠ x) (nj : j ≠ x) (nl : l ≠ x) (t : T i j l) :
    Shown (Splice E w) (put L x) i j l := by
  obtain ⟨dt,S,s,p⟩ := g.needed _ _ _ ni nj nl t
  refine ⟨dt,_,select_splice s _,?_⟩
  rw [put_ne _ ni,put_ne _ nj,put_ne _ nl]
  exact old_close _ p

lemma new_first (h : Reflective T) (cf : CherryFree T) (f : Link T x y)
    (q : Path (Link T) y c) (yc : y ≠ c)
    (e : E w (L y))
    (t : T x i j) : Shown (Splice E w) (put L x) x i j := by
  have dt := h.data.2.1.2 _ _ _ t
  have nj : j ≠ y := fun z => f.2.1 i (z ▸ t)
  have nx := f.1.symm
  have nc : c ≠ x := fun z => f.strict cf (z ▸ link_order h q)
  refine ⟨dt,?_⟩
  rw [put_self,put_ne _ dt.1.symm,put_ne _ dt.2.1.symm]
  by_cases eq : i = y
  · subst i
    obtain ⟨_,S,s,u,a,b,n⟩ := g.needed _ _ _ nx nc dt.2.1.symm (shift_pair h cf f q yc t)
    exact ⟨_,select_splice s _,pair_close (s.keeps e (g.tip _ nx))
      (fun d => n ((g.climbs s e nx nc yc a b).trans d))⟩
  have mask := f.2.2 _ _ dt.1.symm eq dt.2.1.symm nj
  obtain ⟨d,S,s,u,a,b,n⟩ := g.needed _ _ _ nx dt.1.symm dt.2.1.symm (mask.1.mp t)
  exact ⟨_,select_splice s _,sibling_close (g.climbs s e nx dt.1.symm d.1 a b) b n⟩

lemma new_out [Fintype V] (h : Reflective T) (cf : CherryFree T) (f : Link T x y)
    (q : Path (Link T) y c) (yc : y ≠ c)
    (e : E w (L y)) (below : ∀ S, Sel E S → Path S w (L c))
    (t : T i j x) (nj : j ≠ y) : Shown (Splice E w) (put L x) i j x := by
  have dt := h.data.2.1.2 _ _ _ t
  have nx := f.1.symm
  have nc : c ≠ x := fun z => f.strict cf (z ▸ link_order h q)
  refine ⟨dt,?_⟩
  rw [put_self,put_ne _ dt.2.1,put_ne _ dt.2.2]
  by_cases eq : i = y
  · subst i
    have reach : ∃ S, Sel E S ∧ Path S w (L j) := by
      rcases shift_lower h cf f q yc t with rfl|r
      · obtain ⟨S,s⟩ := exists_sel E
        exact ⟨_,s,below _ s⟩
      obtain ⟨_,S,s,u,a,b,n⟩ := g.needed _ _ _ nc dt.2.2 nx r
      have branch := (same_branch s (below _ s) a).resolve_right
        (fun d => n (d.tail (s.keeps e (g.tip _ nx))))
      exact ⟨_,s,branch.trans b⟩
    obtain ⟨S,s,a⟩ := reach
    exact ⟨_,select_splice s _,lower_close (s.free g.dag) (s.keeps e (g.tip _ nx)) a⟩
  have mask := f.2.2 _ _ dt.2.1 eq dt.2.2 nj
  obtain ⟨_,S,s,p⟩ := g.needed _ _ _ dt.2.1 dt.2.2 nx (mask.2.2.mp t)
  exact ⟨_,select_splice s _,outside_close p (s.keeps e (g.tip _ nx))⟩

end Loose

lemma budget_of_real [Fintype V] [Nonempty X] (g : Real E ρ L)
    (m : mass E ≤ k) (t : Contains T (Shown E L)) : Budget T k := by
  obtain ⟨s,N,b,_,r,p⟩ := realize g (cap_of_mass m)
  exact ⟨s,N,b,r.trans m,by rw [p];exact t⟩

lemma insert_pivot [Fintype V] (h : Reflective T) (cf : CherryFree T)
    (m : mass E ≤ k) (g : Loose E ρ L T x) (f : Link T x y)
    (q : Path (Link T) y c) (yc : y ≠ c) (pivot : Pivot E L y c) : Budget T k := by
  obtain ⟨w,e,one,below⟩ := pivot
  have := h.data.1
  refine budget_of_real (g.real_put e one) ((mass_splice one).trans m) ?_
  intro i j l t
  have dt := h.data.2.1.2 _ _ _ t
  by_cases ix : i = x
  · subst i
    exact g.new_first h cf f q yc e t
  by_cases jx : j = x
  · subst j
    exact ((shown_wf _ _).1 _ _ _).mpr
      (g.new_first h cf f q yc e ((h.data.2.1.1 _ _ _).mp t))
  by_cases lx : l = x
  · subst l
    by_cases jy : j = y
    · have iy : i ≠ y := fun t => dt.1 (t.trans jy.symm)
      exact ((shown_wf _ _).1 _ _ _).mpr
        (g.new_out h cf f q yc e below ((h.data.2.1.1 _ _ _).mp t) iy)
    exact g.new_out h cf f q yc e below t jy
  exact g.old_put _ ix jx lx t

lemma repeat_label [Fintype V] (h : Reflective T) (cf : CherryFree T)
    (m : mass E ≤ k) (g : Loose E ρ L T x) (pivot : Pivot E L y c)
    (p : Path (Link T) x y) (xy : x ≠ y) (q : Path (Link T) y c) (yc : y ≠ c) :
    Budget T k := by
  rcases p.cases_tail with eq|⟨a,t,f⟩
  · exact (xy eq.symm).elim
  obtain ⟨M,d,b⟩ := shift_along h g pivot t (f.strict cf) (link_order h q)
  exact insert_pivot h cf m d f q yc b

end ReflectiveLevel
