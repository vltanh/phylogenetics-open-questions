module

public import MasnHardness.Join

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}
variable [DecidableEq α] [DecidableEq β]
  {U H K : Set (GraftVertex V W α)} {x y : W}
  {z : GraftVertex V W α} {s i j : Form (α × β)} {q : Form β}
open GraftVertex

def Form.collapse : Form (α × β) → Form α
  | .leaf x => .leaf x.1
  | .fork l r =>
    if l.collapse = r.collapse then l.collapse else .fork l.collapse r.collapse

omit [DecidableEq β] in
lemma collapse_map (a : α) (q : Form β) : (q.map (Prod.mk a)).collapse = .leaf a := by
  induction q <;> simp [Form.map,Form.collapse, *]

lemma collapse_tags (s : Form (α × β)) : s.collapse.tags = s.tags.image Prod.fst := by
  induction s with
  | leaf x => simp [Form.tags,Form.collapse]
  | fork l r ih it =>
    rw [Form.collapse,Form.tags,image_union,← ih,← it]
    split
    next e => simp [e]
    next => rfl

def optionJoin : Option (Form β) → Option (Form β) → Option (Form β)
  | none, x => x
  | x, none => x
  | some l, some r => some (.fork l r)

def Form.block (a : α) : Form (α × β) → Option (Form β)
  | .leaf x => if x.1 = a then some (.leaf x.2) else none
  | .fork l r => optionJoin (l.block a) (r.block a)

def maybeTags : Option (Form β) → Finset β
  | none => ∅
  | some q => q.tags

lemma option_tags (l r : Option (Form β)) :
    maybeTags (optionJoin l r) = maybeTags l ∪ maybeTags r := by
  cases l <;> cases r <;> simp [optionJoin,maybeTags,Form.tags]

lemma block_tags {b : β} (s : Form (α × β)) : b ∈ maybeTags (s.block a) ↔ (a,b) ∈ s.tags := by
  induction s with
  | leaf x =>
    by_cases e : x.1 = a
    · simp [Form.block,e,maybeTags,Form.tags,Prod.ext_iff]
    · simp [Form.block,e,maybeTags,Form.tags,Prod.ext_iff,Ne.symm e]
  | fork l r ih it => rw [Form.block,option_tags,mem_union,ih,it,Form.tags,mem_union]

omit [DecidableEq β] in
lemma block_map (a c : α) (q : Form β) :
    (q.map (Prod.mk a)).block c = if a = c then some q else none := by
  induction q with
  | leaf b => rfl
  | fork l r ih it =>
    rw [Form.map,Form.block,ih,it]
    split <;> rfl

lemma inner_out (h : Edge (graft N P) (.inner a x) z) :
    ∃ y, z = .inner a y ∧ Edge P x y := by
  rcases g_arc h with ⟨_,_,_,r,_⟩|⟨_,_,_,y,e,r,t⟩
  · contradiction
  · obtain ⟨rfl,rfl⟩ := GraftVertex.inner.inj r
    exact ⟨_,t,e⟩

lemma outer_out (h : Edge (graft N P) (.outer u) z) :
    ∃ v, z = mount N P v ∧ Edge N u v := by
  rcases g_arc h with ⟨_,v,e,r,t⟩|⟨_,_,_,_,_,r,_⟩
  · obtain rfl := outer.inj r
    exact ⟨v,t,e⟩
  · contradiction

lemma inner_span (h : Span (graft N P) U (.inner a x) s) :
    ∃ q : Form β, s = q.map (Prod.mk a) ∧ Span P (GraftVertex.inner a ⁻¹' U) x q := by
  generalize e : GraftVertex.inner a x = z at h
  induction h generalizing x with
  | @tip U z tag m g =>
    obtain ⟨c,b⟩ := tag
    subst z
    change gLabel N P (.inner a x) = some (c,b) at g
    obtain ⟨_,y,m',k⟩ := (g_mark (N:=N) (P:=P)).mp g
    obtain ⟨rfl,rfl⟩ := GraftVertex.inner.inj m'
    exact ⟨.leaf b,rfl,.tip m k⟩
  | pass m f _ ih =>
    subst_vars
    obtain ⟨y,rfl,g⟩ := inner_out f
    obtain ⟨q,rfl,p⟩ := ih rfl
    exact ⟨q,rfl,.pass m g p⟩
  | fork m f g i j d _ _ ih it =>
    subst_vars
    obtain ⟨y,rfl,r⟩ := inner_out f
    obtain ⟨z,rfl,t⟩ := inner_out g
    obtain ⟨l,rfl,p⟩ := ih rfl
    obtain ⟨u,rfl,q⟩ := it rfl
    exact ⟨.fork l u,rfl,.fork m r t (Set.preimage_mono i) (Set.preimage_mono j)
      (d.preimage _) p q⟩

def factorAt (N : Network V α) (P : Network W β) (U : Set (GraftVertex V W α))
    (u : V) (s : Form (α × β)) :=
  Span N (mount N P ⁻¹' U) u s.collapse ∧
  ∀ a q, s.block a = some q → GraftVertex.inner a P.root ∈ U ∧ realizes P q

lemma factor_leaf (h : Span (graft N P) U (mount N P u) s) (e : N.label u = some a) :
    factorAt N P U u s := by
  have hu := h.mem
  rw [mount_leaf P e] at h
  obtain ⟨q,rfl,p⟩ := inner_span h
  refine ⟨by rw [collapse_map]; exact .tip hu e,?_⟩
  intro b t g
  rw [block_map] at g
  split at g
  next eq =>
    subst b
    obtain rfl := Option.some.inj g
    exact ⟨h.mem,p.anywhere⟩
  next => contradiction

omit [DecidableEq β] in
lemma factor_fork (hu : mount N P u ∈ U) (e : Edge N u v) (f : Edge N u w)
    (h : H ⊆ U) (k : K ⊆ U) (d : Disjoint H K)
    (l : factorAt N P H v i) (r : factorAt N P K w j) : factorAt N P U u (.fork i j) := by
  constructor
  · rw [Form.collapse]
    split
    · exact .pass hu e (l.1.mono (Set.preimage_mono h))
    · exact .fork hu e f (Set.preimage_mono h) (Set.preimage_mono k)
        (d.preimage _) l.1 r.1
  · intro a t g
    rw [Form.block] at g
    cases x : i.block a <;> cases y : j.block a <;> rw [x,y] at g
    · contradiction
    · obtain rfl := Option.some.inj g
      exact ⟨k (r.2 _ _ y).1,(r.2 _ _ y).2⟩
    · obtain rfl := Option.some.inj g
      exact ⟨h (l.2 _ _ x).1,(l.2 _ _ x).2⟩
    · exact (Set.disjoint_left.mp d (l.2 _ _ x).1 (r.2 _ _ y).1).elim

lemma factor (h : Span (graft N P) U (mount N P u) s) : factorAt N P U u s := by
  generalize e : mount N P u = z at h
  induction h generalizing u with
  | tip m g =>
    subst_vars
    cases ht : N.label u with
    | some a => exact factor_leaf (.tip m g) ht
    | none =>
      rw [show mount N P u = .outer u from by simp [mount,ht]] at g
      contradiction
  | pass hu e H ih =>
    subst_vars
    cases ht : N.label u with
    | some a => exact factor_leaf (.pass hu e H) ht
    | none =>
      rw [show mount N P u = .outer u from by simp [mount,ht]] at e
      obtain ⟨v,rfl,r⟩ := outer_out e
      have t := ih rfl
      exact ⟨.pass hu r t.1,t.2⟩
  | fork hu e g i j d H K ih it =>
    subst_vars
    cases ht : N.label u with
    | some a => exact factor_leaf (.fork hu e g i j d H K) ht
    | none =>
      rw [show mount N P u = .outer u from by simp [mount,ht]] at e g
      obtain ⟨v,rfl,r⟩ := outer_out e
      obtain ⟨w,rfl,t⟩ := outer_out g
      exact factor_fork hu r t i j d (ih rfl) (it rfl)

end
end MasnHardnessChallenge
