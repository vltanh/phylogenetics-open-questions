module

public import TreeThresholds.Project

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {i : Input X} {p q : Label X} {μ : Profile X}

variable {k : ℕ} {s t : Finset X}

variable [Fintype X]

structure Plan (i : Input X) (μ : Profile X) (k : ℕ) where
  good : Admissible i μ
  top : Good i μ k univ
  parts : Finset X → Finset (Finset X)
  ok : ∀ s, Good i μ k s → (parts s).card ≤ k ∧ (∀ t ∈ parts s, t ⊂ s) ∧
    Fits i μ s (parts s) ∧ ∀ t ∈ parts s, Good i μ k t

lemma has_plan (a : Admissible i μ) (h : Good i μ k univ) : Nonempty (Plan i μ k) := by
  classical
  have aux (s : Finset X) : ∃ B : Finset (Finset X), Good i μ k s →
      B.card ≤ k ∧ (∀ t ∈ B, t ⊂ s) ∧ Fits i μ s B ∧ ∀ t ∈ B, Good i μ k t := by
    by_cases hs : Good i μ k s
    · obtain ⟨B,hb⟩ := next_sets hs
      exact ⟨B,fun _ => hb⟩
    exact ⟨∅,fun he => (hs he).elim⟩
  choose parts hparts using aux
  exact ⟨⟨a,h,parts,hparts⟩⟩

namespace Plan
variable (P : Plan i μ k)

def edge (s t : Finset X) := t ∈ P.parts s

def active : Set (Finset X) := {s | ReflTransGen P.edge univ s}

lemma root_mem : univ ∈ P.active := ReflTransGen.refl

lemma child {s t : Finset X} (hu : s ∈ P.active) (he : P.edge s t) :
    t ∈ P.active := ReflTransGen.tail hu he

lemma valid {s : Finset X} (hs : s ∈ P.active) : Good i μ k s := by
  change ReflTransGen P.edge univ s at hs
  induction hs with
  | refl => exact P.top
  | tail _ e ih => exact (P.ok _ ih).2.2.2 _ e

lemma step {s t : Finset X} (hs : s ∈ P.active) (e : P.edge s t) :
    t ⊂ s := (P.ok _ (P.valid hs)).2.1 _ e

lemma route {s : Finset X} (hs : s ∈ P.active) (hp : Support i p) (sub : p.val ⊆ s)
    (hn : μ p ≠ s) : ∃ t, P.edge s t ∧ p.val ⊆ t :=
  (P.ok _ (P.valid hs)).2.2.1 _ hp sub hn

lemma marked (hp : Support i p) : μ p ∈ P.active := by
  suffices ∀ s ∈ P.active, p.val ⊆ s → μ p ∈ P.active from
    this univ P.root_mem (subset_univ _)
  intro s hs sub
  generalize he : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases h : μ p = s
    · exact h.symm ▸ hs
    obtain ⟨t,e,ht⟩ := P.route hs hp sub h
    exact ih t.card (he ▸ card_lt_card (P.step hs e)) t (P.child hs e) ht rfl

lemma single_mem (x : X) : {x} ∈ P.active :=
  P.good.leaves x ▸ P.marked (supported_single i x)

lemma edge_not_single {s t : Finset X} (hs : s ∈ P.active) (e : P.edge s t) (x : X) :
    s ≠ {x} := by
  have h := card_lt_card (P.step hs e)
  have hn := card_pos.mpr (nonempty_good (P.valid (P.child hs e)))
  intro he
  rw [he,card_singleton] at h
  omega

lemma sink_single {s : Finset X} (hs : s ∈ P.active) (h : ¬ ∃ t, P.edge s t) :
    ∃ x, {x} = s := by
  obtain ⟨x,hx⟩ := nonempty_good (P.valid hs)
  refine ⟨x,?_⟩
  by_contra hn
  obtain ⟨t,e,_⟩ := P.route hs (supported_single _ x) (singleton_subset_iff.mpr hx)
    ((P.good.leaves x).symm ▸ hn)
  exact h ⟨t,e⟩

def graph : Diagram X P.active where
  edge u v := P.edge u.val v.val
  rank u := u.val.card
  lower := fun {u _} e => card_lt_card (P.step u.property e)
  leaf x := ⟨{x},P.single_mem x⟩
  labels := by
    intro x y he
    have h : ({x} : Finset X) = {y} := congrArg Subtype.val he
    simpa using h
  sinks v := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := P.sink_single v.property (by
        rintro ⟨t,e⟩
        exact h ⟨⟨t,P.child v.property e⟩,e⟩)
      exact ⟨x,Subtype.ext hx⟩
    rintro ⟨x,rfl⟩ ⟨u,e⟩
    exact P.edge_not_single (P.single_mem x) e x rfl

lemma reachable (s : Finset X) (hs : s ∈ P.active) :
    P.graph.Reach ⟨univ,P.root_mem⟩ ⟨s,hs⟩ := by
  change ReflTransGen P.edge univ s at hs
  induction hs with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e

lemma rooted : P.graph.Rooted := by
  exact ⟨⟨univ,P.root_mem⟩,fun v => P.reachable v.val v.property⟩

lemma plain : P.graph.NoUnary := by
  intro u v e
  have sub := P.step u.property e
  obtain ⟨x,hx,hx'⟩ := (Finset.ssubset_iff_of_subset sub.1).mp sub
  have hn : μ (single x) ≠ u.val := by
    rw [P.good.leaves]
    exact (P.edge_not_single u.property e x).symm
  obtain ⟨t,g,ht⟩ := P.route u.property (supported_single _ x) (singleton_subset_iff.mpr hx) hn
  refine ⟨⟨t,P.child u.property g⟩,g,?_⟩
  intro he
  have he' : t = v.val := congrArg Subtype.val he
  exact hx' (he' ▸ ht (mem_singleton_self x))

lemma degree : P.graph.DegreeBound k := by
  intro u
  let into (s : ↥(P.parts u.val)) : P.active := ⟨s.val,P.child u.property s.property⟩
  refine ⟨(P.parts u.val).attach.image into,?_,?_⟩
  · apply card_image_le.trans
    rw [card_attach]
    exact (P.ok _ (P.valid u.property)).1
  intro v
  constructor
  · intro e
    exact mem_image.mpr ⟨⟨v.val,e⟩,mem_attach _ _,rfl⟩
  intro h
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  exact s.property

noncomputable def mark (p : Label X) : P.active := by
  classical
  exact if hp : Support i p then ⟨μ p,P.marked hp⟩ else ⟨univ,P.root_mem⟩

lemma marking (hp : Support i p) : (P.mark p).val = μ p := by
  classical
  simp [mark,hp]

lemma certificate : P.graph.Local i μ Subtype.val P.mark := by
  refine ⟨fun _ => rfl,fun u _ e => (P.step u.property e).1,
    fun _ hp => P.marking hp,?_⟩
  intro u p hp sub hn
  have h : μ p ≠ u.val := by
    intro e
    exact hn (Subtype.ext (e.symm.trans (P.marking hp).symm))
  obtain ⟨t,g,ht⟩ := P.route u.property hp sub h
  exact ⟨⟨t,P.child u.property g⟩,g,ht⟩

end Plan

/-- `thm:branch` A successful cover table constructs a rooted network by strict descent. -/
theorem build_network (i : Input X) (μ : Profile X) (k : ℕ)
    (a : Admissible i μ) (top : Good i μ k univ) : BoundedRealization i k := by
  obtain ⟨P⟩ := has_plan a top
  exact ⟨P.active,P.graph,P.rooted,P.plain,P.degree,expand_realizes a P.certificate⟩

/-- `thm:branch` A degree bound permits witnesses on distinct nonempty subsets. -/
theorem branch_criterion (i : Input X) (k : ℕ) :
    BoundedRealization i k ↔ ∃ μ, Admissible i μ ∧ Good i μ k univ := by
  constructor
  · rintro ⟨_,G,hr,_,hb,hG⟩
    exact bounded_projection i k G hr hb hG
  rintro ⟨μ,a,top⟩
  exact build_network _ _ _ a top

end TreeThresholdsDraft.Proof
