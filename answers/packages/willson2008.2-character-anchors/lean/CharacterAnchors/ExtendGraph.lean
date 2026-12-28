module

public import CharacterAnchors.Insert

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {E : Extension n} {B : Network n} {G : Genome} {P : Finset (Fin n)}

namespace Extends

lemma independent (e : Extends E B G P) (h : GraphAxioms E.network) : Independent B P := by
  intro a ha b hb ab
  exact E.old.injective (by
    by_contra ne
    exact distinct_parents h ((e.enters _).mpr ha) ((e.enters _).mpr hb) ne (e.anc ab))

lemma cycle_free (e : Extends E B G P) (g : GraphAxioms B) (v : Fin (n+1)) :
    ¬ TransGen (Arc E.network) v v := by
  intro p
  obtain ⟨u,q,r⟩ : ∃ u, Anc E.network v u ∧ Arc E.network u v := by
    cases p with
    | single a => exact ⟨_,.refl,a⟩
    | tail q r => exact ⟨_,q.to_reflTransGen,r⟩
  rcases e.total v with rfl|⟨w,rfl⟩
  · have eq := terminal e.tip q
    subst u
    exact no_child e.tip r
  obtain ⟨b,eq,arc⟩ := e.parent_old r
  exact backward g arc (e.anc_reverse q eq)

lemma reduced (e : Extends E B G P) (g : GraphAxioms B) (ok : Independent B P)
    (u v : Fin (n+1)) (uv : Arc E.network u v) :
    ¬ ∃ w, w ≠ u ∧ w ≠ v ∧ Anc E.network u w ∧ Anc E.network w v := by
  rintro ⟨w,wu,wv,uw,wv'⟩
  rcases e.total u with rfl|⟨a,rfl⟩
  · exact no_child e.tip uv
  rcases e.total w with rfl|⟨b,rfl⟩
  · exact wv (terminal e.tip wv')
  have ab : Anc B a b := e.anc_reverse uw rfl
  rcases e.total v with rfl | ⟨c,rfl⟩
  · obtain ⟨c,hc,bc⟩ := e.anc_tip wv'
    have eq := ok a ((e.enters _).mp uv) c hc (ab.trans bc)
    subst c
    exact wu (congrArg E.old (antisymmetric g bc ab))
  exact g.2.1 _ _ ((e.old_arc _ _).mp uv)
    ⟨b,fun eq => wu (congrArg E.old eq),fun eq => wv (congrArg E.old eq),
      ab, e.anc_reverse wv' rfl⟩

lemma graph (e : Extends E B G P) (g : GraphAxioms B) (np : P.Nonempty)
    (ok : Independent B P) : GraphAxioms E.network := by
  refine ⟨fun v => ⟨?_,e.cycle_free g v⟩,e.reduced g ok,?_,?_,?_⟩
  · rw [e.root_eq]
    rcases e.total v with rfl | ⟨w,rfl⟩
    · obtain ⟨u,hu⟩ := np
      exact (e.anc (g.1 u).1).tail ((e.enters _).mpr hu)
    exact e.anc (g.1 w).1
  · rw [e.root_eq,e.seen]
    exact g.2.2.1
  · intro v hv
    rcases e.total v with rfl|⟨w,rfl⟩
    · exact e.sampled
    apply (e.seen w).mpr
    apply g.2.2.2.1
    rw [card_le_one_iff] at hv ⊢
    intro a b ha hb
    exact E.old.injective (hv (child_iff.mpr ((e.old_arc _ _).mpr (child_iff.mp ha)))
      (child_iff.mpr ((e.old_arc _ _).mpr (child_iff.mp hb))))
  intro v
  rcases e.total v with rfl|⟨w,rfl⟩
  · exact ⟨E.leaf,e.sampled,.refl⟩
  obtain ⟨a,ha,p⟩ := g.2.2.2.2 w
  exact ⟨E.old a,(e.seen _).mpr ha,e.normalPath p⟩

lemma size_tip (e : Extends E B G P) :
    (Parents E.network E.leaf).card = P.card := by rw [e.tip_parents,card_map]

lemma at_most (e : Extends E B G P) (k : AtMostTwo B) (hp : P.card ≤ 2) :
    AtMostTwo E.network := by
  intro v
  rcases e.total v with rfl|⟨w,rfl⟩
  · exact e.size_tip.le.trans hp
  rw [e.parents,card_map]
  exact k w

lemma old_normal (e : Extends E B G P) (positive : PositiveNormals B)
    (tip : Normal E.network E.leaf → (E.network.origin E.leaf).Nonempty) :
    PositiveNormals E.network := by
  intro v ne hv
  rcases e.total v with rfl|⟨w,rfl⟩
  · exact tip hv
  rw [e.origin]
  rw [e.root_eq] at ne
  exact positive w (fun eq => ne (congrArg E.old eq)) ((e.normal_old w).mp hv)

lemma fresh_tip (e : Extends E B G P) (h : SimpleHomoplasy E.network) :
    E.network.origin E.leaf = newOrigin B G := by
  rw [← privateSet h e.tip]
  ext i
  simp only [privateSites,mem_filter,e.genome,newOrigin,mem_sdiff,mem_biUnion]
  constructor
  · rintro ⟨hi,priv⟩
    refine ⟨hi,?_⟩
    rintro ⟨u,hu,iu⟩
    have m : E.old u ∈ support E.network i :=
      mem_support.mpr ⟨(e.seen _).mpr hu,(e.mutated u).symm ▸ iu⟩
    rw [priv,mem_singleton] at m
    exact e.old_ne _ m
  rintro ⟨hi,new⟩
  refine ⟨hi, eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
  · rw [mem_support,e.genome]
    exact ⟨e.sampled,hi⟩
  intro v hv
  rcases e.total v with eq | ⟨w,rfl⟩
  · exact eq
  rw [mem_support,e.seen,e.mutated] at hv
  exact (new ⟨w,hv⟩).elim

end Extends

end CharacterAnchors
