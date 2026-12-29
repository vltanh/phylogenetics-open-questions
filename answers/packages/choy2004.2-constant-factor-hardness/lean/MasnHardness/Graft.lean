module

public import MasnHardness.GraftDegree

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
  [DecidableEq X] [DecidableEq Y]

variable {N : Network V α} {P : Network W β} {u v w : V} {a : α} {b : β}

open GraftVertex

variable [DecidableEq α]

lemma g_inner_strict {x : W} {y : GraftVertex V W α}
    (h : Relation.TransGen (fun r s => (r,s) ∈ gArcs N P) (inner a x) y) :
    ∃ z, y = inner a z ∧ Strict P x z := by
  induction h with
  | single h =>
    rcases g_arc h with ⟨_,_,_,g,_⟩|⟨a',_,i,j,e,g,rfl⟩
    · contradiction
    obtain ⟨rfl,rfl⟩ := inner.inj g
    exact ⟨j,rfl,.single e⟩
  | tail _ h ih =>
    obtain ⟨z,rfl,u⟩ := ih
    rcases g_arc h with ⟨_,_,_,g,_⟩|⟨a',_,i,j,e,g,rfl⟩
    · contradiction
    obtain ⟨rfl,rfl⟩ := inner.inj g
    exact ⟨j,rfl,u.tail e⟩

lemma g_acyclic (N : Network V α) (P : Network W β) (x : GraftVertex V W α) :
    ¬Relation.TransGen (fun r s => (r,s) ∈ gArcs N P) x x := by
  intro h
  cases x with
  | inner a y =>
    obtain ⟨z,e,g⟩ := g_inner_strict h
    have t := (inner.inj e).2
    subst z
    exact P.acyclic _ g
  | outer v =>
    have a : ∀ {y : GraftVertex V W α},
        Relation.TransGen (fun r s => (r,s) ∈ gArcs N P) (outer v) y →
        ∀ w, y = outer w → Strict N v w := by
      intro y t
      induction t with
      | single g =>
        intro w d
        rw [d] at g
        rcases g_arc g with ⟨i,j,e,r,c⟩|⟨_,_,_,_,_,r,_⟩
        · obtain rfl := outer.inj r
          unfold mount at c
          cases k : N.label j <;> simp only [k] at c
          · obtain rfl := outer.inj c
            exact .single e
          · contradiction
        · contradiction
      | tail _ g ih =>
        intro w d
        rw [d] at g
        rcases g_arc g with ⟨i,j,e,r,c⟩|⟨_,_,_,_,_,_,r⟩
        · unfold mount at c
          cases k : N.label j <;> simp only [k] at c
          · obtain rfl := outer.inj c
            exact (ih _ r).tail e
          · contradiction
        · contradiction
    exact N.acyclic v (a h _ rfl)

lemma g_rooted (N : Network V α) (P : Network W β) (x : GraftVertex V W α)
    (h : x ∈ gNodes N P) :
    Relation.ReflTransGen (fun r s => (r,s) ∈ gArcs N P) (mount N P N.root) x := by
  have m : ∀ i ∈ N.vertices, Relation.ReflTransGen (fun r s => (r,s) ∈ gArcs N P)
      (mount N P N.root) (mount N P i) := fun i hi =>
    Relation.ReflTransGen.lift (r := Edge N) (p := fun r s => (r,s) ∈ gArcs N P)
      (mount N P) (fun _ _ => g_mount_arc P) _ _ (N.rooted i hi)
  rcases g_node h with ⟨i,hi,rfl⟩|⟨a,ha,j,hj,rfl⟩
  · exact m i hi
  obtain ⟨i,hi⟩ := labels_iff.mp ha
  have t := m i (lab_mem hi)
  rw [mount_leaf P hi] at t
  exact t.trans (Relation.ReflTransGen.lift (r := Edge P) (p := fun r s => (r,s) ∈ gArcs N P)
    (inner a) (fun _ _ => g_inner_arc ha) _ _ (P.rooted j hj))

lemma g_predecessor (N : Network V α) (P : Network W β) (x : GraftVertex V W α)
    (h : x ∈ gNodes N P) (hn : x ≠ mount N P N.root) :
    (∃ i ∈ N.vertices, i ≠ N.root ∧ x = mount N P i) ∨
    (∃ a ∈ Labels N, ∃ j ∈ P.vertices, j ≠ P.root ∧ x = inner a j) := by
  rcases g_node h with ⟨i,hi,rfl⟩|⟨a,ha,j,hj,rfl⟩
  · exact Or.inl ⟨i,hi,fun e => hn (congrArg (mount N P) e),rfl⟩
  by_cases e : j = P.root
  · subst j
    obtain ⟨i,hi⟩ := labels_iff.mp ha
    exact Or.inl ⟨i,lab_mem hi,fun d => hn ((mount_leaf P hi).symm.trans
      (congrArg (mount N P) d)),(mount_leaf P hi).symm⟩
  · exact Or.inr ⟨a,ha,j,hj,e,rfl⟩

lemma g_in (N : Network V α) (P : Network W β) (x : GraftVertex V W α)
    (h : x ∈ gNodes N P) (hn : x ≠ mount N P N.root) :
    1 ≤ (incoming (gArcs N P) x).card ∧ (incoming (gArcs N P) x).card ≤ 2 := by
  rcases g_predecessor N P x h hn with ⟨i,hi,e,rfl⟩|⟨a,ha,j,hj,e,rfl⟩
  · rw [g_outer_in]
    exact N.bounded_indegree i hi e
  · rw [g_inner_in ha e]
    exact P.bounded_indegree j hj e

lemma g_out (N : Network V α) (P : Network W β) (x : GraftVertex V W α)
    (h : x ∈ gNodes N P) : (outgoing (gArcs N P) x).card ≤ 2 := by
  cases x with
  | outer i =>
    obtain ⟨hi,e⟩ := g_node_outer h
    rw [g_outer_out P e]
    exact N.bounded_outdegree i hi
  | inner a j =>
    obtain ⟨ha,hj⟩ := g_node_inner h
    rw [g_inner_out P ha]
    exact P.bounded_outdegree j hj

lemma g_mark {x : GraftVertex V W α} :
    gLabel N P x = some (a,b) ↔ a ∈ Labels N ∧ ∃ y, x = inner a y ∧ P.label y = some b := by
  cases x with
  | outer _ => simp [gLabel]
  | inner c z =>
    by_cases h : c ∈ Labels N
    · cases e : P.label z <;> simp [gLabel,h,e]
      aesop
    · simp [gLabel,h]
      aesop

lemma g_sink (N : Network V α) (P : Network W β) (x : GraftVertex V W α) :
    (∃ a, gLabel N P x = some a) ↔
      x ∈ gNodes N P ∧ (outgoing (gArcs N P) x).card = 0 := by
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    obtain ⟨ha,y,rfl,h⟩ := g_mark.mp e
    rw [g_inner_out P ha]
    exact ⟨g_inner_node ha (lab_mem h),((P.sink_iff y).mp ⟨_,h⟩).2⟩
  · rintro ⟨hx,z⟩
    cases x with
    | outer i =>
      obtain ⟨hi,e⟩ := g_node_outer hx
      rw [g_outer_out P e] at z
      obtain ⟨a,ha⟩ := (N.sink_iff i).mpr ⟨hi,z⟩
      rw [e] at ha
      contradiction
    | inner a j =>
      obtain ⟨ha,hj⟩ := g_node_inner hx
      rw [g_inner_out P ha] at z
      obtain ⟨b,hb⟩ := (P.sink_iff j).mpr ⟨hj,z⟩
      exact ⟨(a,b),g_mark.mpr ⟨ha,j,rfl,hb⟩⟩

lemma g_distinct {x y : GraftVertex V W α} {c : α × β}
    (h : gLabel N P x = some c) (e : gLabel N P y = some c) : x = y := by
  obtain ⟨a,b⟩ := c
  obtain ⟨_,i,rfl,hi⟩ := g_mark.mp h
  obtain ⟨_,j,rfl,hj⟩ := g_mark.mp e
  exact congrArg _ (P.distinct_labels hi hj)

/-- Replace every outer leaf by an inner copy, identifying its root with the leaf. -/
def graft {V W α β : Type}
    [DecidableEq V] [DecidableEq W] [DecidableEq α] [DecidableEq β]
    (N : Network V α) (P : Network W β) : Network (GraftVertex V W α) (α × β) where
  vertices := gNodes N P
  arcs := gArcs N P
  root := mount N P N.root
  label := gLabel N P
  root_mem := g_mount_node _ N.root_mem
  arc_closed := fun _ => g_src
  acyclic := g_acyclic _ _
  rooted := g_rooted _ _
  root_indegree := (g_outer_in _ _ _).trans N.root_indegree
  bounded_indegree := g_in _ _
  bounded_outdegree := g_out _ _
  sink_iff := g_sink _ _
  distinct_labels := g_distinct

end
end MasnHardnessChallenge
