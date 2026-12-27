module

public import FullTreeClosure.NetworkDefs
public import FullTreeClosure.Plus

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X V : Type*} {G : Diagram X V} {u v w : V} {p q r : Label X}

lemma reach_rank (h : G.Reach u v) : G.rank v ≤ G.rank u := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (G.down e).le.trans ih

lemma antisymm_path (h : G.Reach u v) (k : G.Reach v u) : u = v := by
  rcases h.cases_head with e|⟨w,g,t⟩
  · exact e
  exact ((G.down g).not_ge (reach_rank (t.trans k))).elim

lemma least_unique (h : G.Least p u) (k : G.Least p v) : u = v :=
  antisymm_path (k.2 _ h.1) (h.2 _ k.1)

/-- `lem:semantic` The unique minimal common ancestor is the least common ancestor. -/
theorem least_iff_unique (G : Diagram X V) (p : Label X) (v : V) :
    G.Least p v ↔ G.Minimal p v ∧ ∀ w, G.Minimal p w → w = v := by
  classical
  constructor
  · intro h
    exact ⟨⟨h.1,fun _ hu k => antisymm_path (h.2 _ hu) k⟩,
      fun _ hw => (hw.2 _ h.1 (h.2 _ hw.1)).symm⟩
  rintro ⟨h,k⟩
  refine ⟨h.1,?_⟩
  intro a ha
  have ex : ∃ n, ∃ w, G.Reach a w ∧ G.Common p w ∧ G.rank w = n :=
    ⟨_,a,.refl,ha,rfl⟩
  obtain ⟨w,t,b,e⟩ := Nat.find_spec ex
  suffices hw : G.Minimal p w from k w hw ▸ t
  refine ⟨b,?_⟩
  intro z hz f
  rcases f.cases_head with e'|⟨x,g,l⟩
  · exact e'.symm
  have low := Nat.find_min' ex (show ∃ y, G.Reach a y ∧ G.Common p y ∧ G.rank y = G.rank z
    from ⟨z,t.trans f,hz,rfl⟩)
  exact ((G.down g).not_ge (e.le.trans (low.trans (reach_rank l)))).elim

lemma full_transitive (h : G.full p q) (k : G.full q r) : G.full p r := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,f⟩ := k
  obtain rfl := least_unique hb hc
  exact ⟨a,d,ha,hd,f.trans e⟩

lemma below_ancestor (h : G.full p q) (hq : G.Least q w) (x : X) (hx : x ∈ p.val) :
    G.Reach w (G.leaf x) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain rfl := least_unique hq hb
  exact e.trans (ha.1 _ hx)

variable [DecidableEq X] {A : Finset (Comparison X)}

lemma leaf_least (G : Diagram X V) (x : X) : G.Least (diagonal x) (G.leaf x) := by
  refine ⟨?_,fun _ h => h _ (mem_singleton_self _)⟩
  intro y hy
  obtain rfl : y = x := mem_singleton.mp hy
  exact .refl

omit [DecidableEq X] in
lemma leaf_point {x y : X} (h : G.Reach (G.leaf x) (G.leaf y)) : x = y := by
  rcases h.cases_head with e|⟨z,g,_⟩
  · exact G.labels e
  exact ((G.sinks _).mpr ⟨x,rfl⟩ ⟨z,g⟩).elim

lemma plus_sound (h : G.Realizes A) (e : Plus A p q) : G.full p q := by
  apply e G.full
  refine ⟨fun _ _ k => (h.2 _ _ k).1,fun _ _ _ => full_transitive,?_,?_⟩
  · intro a ha
    obtain ⟨v,hv⟩ := h.1 _ ha
    exact ⟨v,v,hv,hv,.refl⟩
  intro a b ha seen
  obtain ⟨u,hu⟩ := h.1 _ ha
  obtain ⟨x,hx⟩ := has_point a
  obtain ⟨_,⟨_,v,_,hv,_⟩,_⟩ := seen x hx
  refine ⟨u,v,hu,hv,hu.2 _ ?_⟩
  intro y hy
  obtain ⟨c,k,hm⟩ := seen y hy
  exact below_ancestor k hv _ hm

lemma plus_faithful (h : G.Realizes A) : Faithful (Plus A) A := by
  intro a b e
  exact ⟨plus_raw e,path_plus (raw_support e).2,fun g => (h.2 _ _ e).2.mpr (plus_sound h g)⟩

lemma from_faithful (h : Faithful G.full A) : G.Realizes A := by
  refine ⟨?_,h⟩
  intro a ha
  rcases ha with s|⟨b,e⟩|⟨b,e⟩
  · obtain ⟨x,rfl⟩ := singleton_label s
    exact ⟨_,leaf_least _ _⟩
  · obtain ⟨u,_,hu,_⟩ := (h _ _ e).1
    exact ⟨u,hu⟩
  obtain ⟨_,v,_,hv,_⟩ := (h _ _ e).1
  exact ⟨v,hv⟩

end FullTreeClosureDraft.Proof
