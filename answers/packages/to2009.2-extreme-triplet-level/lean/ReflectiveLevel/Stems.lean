module

public import ReflectiveLevel.Order

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}

structure Stems (E : V → V → Prop) (ρ : V) (L p : X → V) : Prop extends Real E ρ L where
  at_label : ∀ i, E (p i) (L i)
  different : Function.Injective p

def Stroke (E : V → V → Prop) (p : X → V) (a b : X) :=
  E (p a) (p b) ∧ ¬ Join E (p b)

def First (E : V → V → Prop) (p : X → V) (i : X) := ∀ j, ¬ Stroke E p j i

abbrev Chain (E : V → V → Prop) (p : X → V) := Path (Stroke E p)

lemma Sel.keeps (s : Sel E S) {u v} (e : E u v) (h : One (Inp E v)) : S u v := by
  obtain ⟨w,t⟩ := s.enter e
  exact h (s.sub t) e ▸ t

lemma Real.last_edge (g : Real E ρ L) {u v} (s : Sel E S)
    (e : E v (L i)) (t : Path S u (L i)) (ne : u ≠ L i) : Path S u v := by
  rcases t.cases_tail with eq|⟨x,r,d⟩
  · exact (ne eq.symm).elim
  exact g.tip i (s.sub d) e ▸ r

lemma Real.same_parent (g : Real E ρ L) {u} (e : E u (L i)) (d : E u (L j)) :
    Above (Shown E L) i j := by
  rintro z ⟨dt,S,s,a,b,c,h⟩
  have ne : a ≠ L i := by
    rintro rfl
    exact g.incomparable dt.1 (path_sub s.sub c)
  exact h ((g.last_edge s e b ne).tail (s.keeps d (g.tip _)))

lemma stems [Fintype X] (b : Binary N) (many : 2 ≤ Fintype.card X) (cf : CherryFree T)
    (c : Contains T (Displays N)) : ∃ p, Stems N.Arc N.root N.label p := by
  have g := graph b
  have pre (x : X) : ∃ u, N.Arc u (N.label x) := by
    rcases (g.route x).cases_tail with eq|⟨u,_,e⟩
    · have all (y) : x = y := g.inj (dag_anti g.dag (eq.symm ▸ g.route y)
        (by
          have p := g.route y
          rw [← eq] at p
          rcases p.cases_head with h|⟨z,e,_⟩
          · rw [h]
          exact (g.leaf _ _ e).elim))
      have one := Fintype.card_le_one_iff_subsingleton.mpr
        (show Subsingleton X from ⟨fun a b => (all a).symm.trans (all b)⟩)
      omega
    exact ⟨u,e⟩
  choose p edge using pre
  rw [display_eq b] at c
  refine ⟨p,g,edge,?_⟩
  intro i j t
  exact Above.anti cf (fun _ h => g.same_parent (edge i) (t.symm ▸ edge j) _ (c _ _ _ h))
    (fun _ h => g.same_parent (edge j) (t ▸ edge i) _ (c _ _ _ h))

namespace Stems

variable (g : Stems E ρ L p)
include g

lemma apart (i j) : p i ≠ L j :=
  fun t => g.leaf j _ (t ▸ g.at_label i)

lemma step_one (a : Stroke E p i j) (b : Stroke E p i l) : j = l := by
  have q := g.pout _ (g.at_label i) a.1 b.1 (g.apart j i).symm
  exact g.different (q.resolve_left (g.apart l i)).symm

lemma step_parent : Sel (Stroke E p) (Stroke E p) := by
  refine ⟨fun _ _ t => t,fun x _ e => ⟨x,e⟩,?_⟩
  intro i j l a b
  exact g.different (not_not.mp a.2 a.1 b.1)

lemma comparable (a : Chain E p i j) (b : Chain E p i l) : Chain E p j l ∨ Chain E p l j := by
  induction a using ReflTransGen.head_induction_on with
  | refl => exact .inl b
  | @head x y t f ih =>
    rcases b.cases_head with rfl|⟨z,q,u⟩
    · exact .inr (.head t f)
    exact ih ((g.step_one t q).symm ▸ u)

omit g in
lemma selects (s : Sel E S) (h : Chain E p i j) : Path S (p i) (p j) :=
  path_map (fun _ _ e => .single (s.keeps e.1 (not_not.mp e.2))) h

lemma ordered (h : Chain E p i j) : Above (Shown E L) i j := by
  rintro z ⟨dt,S,s,u,f,q,n⟩
  have ne : u ≠ L i := by
    rintro rfl
    exact g.toReal.incomparable dt.1 (path_sub s.sub q)
  exact n (((g.toReal.last_edge s (g.at_label _) f ne).trans (selects s h)).tail
    (s.keeps (g.at_label _) (g.tip _)))

lemma first_reaches [Fintype V] (i : X) : ∃ b, First E p b ∧ Chain E p b i := by
  induction eq : depth E (p i) using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases t : First E p i
    · exact ⟨i,t,.refl⟩
    unfold First at t
    push Not at t
    obtain ⟨a,e⟩ := t
    obtain ⟨b,h,q⟩ := ih _ ((depth_inc g.dag e.1).trans_eq eq) a rfl
    exact ⟨b,h,.tail q e⟩

end Stems

lemma chain_path (h : Chain E p i j) : Path E (p i) (p j) :=
  path_map (fun _ _ e => .single e.1) h

lemma first_unique (a : First E p i) (h : Chain E p j i) : j = i := by
  rcases h.cases_tail with eq|⟨v,_,e⟩
  · exact eq.symm
  exact (a v e).elim

namespace Stems

variable [Fintype V] (g : Stems E ρ L p)
include g

noncomputable def base (i : X) := (g.first_reaches i).choose

lemma base_first (i) : First E p (g.base i) := (g.first_reaches i).choose_spec.1
lemma base_reaches (i) : Chain E p (g.base i) i := (g.first_reaches i).choose_spec.2

lemma base_eq (h : Chain E p i j) : g.base i = g.base j := by
  rcases same_branch g.step_parent ((g.base_reaches i).trans h) (g.base_reaches j) with t|t
  · exact first_unique (g.base_first _) t
  exact (first_unique (g.base_first _) t).symm

lemma line (e : g.base i = g.base j) : Chain E p i j ∨ Chain E p j i :=
  g.comparable (g.base_reaches i) (e.symm ▸ g.base_reaches j)

lemma step_strict (h : Stroke E p i j) : depth E (p i) < depth E (p j) :=
  depth_inc g.dag h.1

omit [Fintype V] in
lemma before_step (h : Stroke E p i j) (q : Chain E p x j) (ne : x ≠ j) :
    Chain E p x i := by
  rcases q.cases_tail with eq|⟨z,t,r⟩
  · exact (ne eq.symm).elim
  exact g.step_parent.one r h ▸ t

lemma intercept {a} (h : Chain E p i j) (q : Path E (p a) (p j))
    (ne : g.base a ≠ g.base j) : Path E (p a) (p i) := by
  induction h with
  | refl => exact q
  | @tail x y f e ih =>
    rcases q.cases_tail with eq|⟨z,t,r⟩
    · exact (ne (congrArg g.base (g.different eq).symm)).elim
    have q' : Path E (p a) (p x) := not_not.mp e.2 r e.1 ▸ t
    exact ih q' (fun t => ne (t.trans (g.base_eq (.single e))))

lemma guard (h : g.base i = g.base j) (no : ¬ Path E (p (g.base i)) (p l)) :
    Guard (Shown E L) i j l := by
  have close {S} (s : Sel E S) : Close S (L i) (L j) (L l) := by
    refine ⟨p (g.base i),(selects s (g.base_reaches i)).tail (s.keeps (g.at_label i) (g.tip i)),
      (selects s (h.symm ▸ g.base_reaches j)).tail (s.keeps (g.at_label j) (g.tip j)),?_⟩
    intro q
    exact no (path_sub s.sub (g.toReal.last_edge s (g.at_label l) q (g.apart _ _)))
  constructor
  · rintro ⟨_,S,s,t⟩
    exact conflict s (close s) t
  rintro ⟨_,S,s,t⟩
  exact conflict s (close s).swap t

lemma external (ij : g.base i = g.base j) (li : g.base l ≠ g.base i)
    (no : ¬ Guard (Shown E L) i j l) (x) (hx : g.base x = g.base i) :
    ¬ Path E (p (g.base l)) (p x) := by
  have f : Path E (p (g.base i)) (p l) := by_contra fun t => no (g.guard ij t)
  have fi := g.intercept (g.base_reaches l) f
    (fun e => li (e.symm.trans (g.base_eq (g.base_reaches i))))
  intro t
  have back := g.intercept (g.base_reaches x) t
    (fun e => li ((g.base_eq (g.base_reaches l)).symm.trans (e.trans hx)))
  rw [hx] at back
  exact li (g.different (dag_anti g.dag back fi))

end Stems

end ReflectiveLevel
