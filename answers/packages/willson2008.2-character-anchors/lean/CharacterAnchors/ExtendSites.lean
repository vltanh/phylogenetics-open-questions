module

public import CharacterAnchors.ExtendGraph

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {E : Extension n} {B : Network n} {G : Genome} {P : Finset (Fin n)}

lemma unseen (hb : SimpleHomoplasy B) (v : Fin n) :
    Disjoint (newOrigin B G) (B.mutated v) := by
  apply disjoint_left.mpr
  intro i hi hv
  obtain ⟨x,hx⟩ := visible hb hv
  exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨x,mem_support.mp hx⟩)

namespace Extends

lemma mapped (e : Extends E B G P) (S : Finset (Fin n)) (g : Genome) :
    (S.map E.old).biUnion (fun p => g ∩ E.network.mutated p) =
      S.biUnion (fun p => g ∩ B.mutated p) := by
  ext i
  simp only [mem_biUnion,mem_map,mem_inter]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,hi,hp⟩
    exact ⟨v,hv,hi,e.mutated v ▸ hp⟩
  rintro ⟨v,hv,hi,hp⟩
  exact ⟨_,⟨v,hv,rfl⟩,hi,(e.mutated v).symm ▸ hp⟩

lemma old_disjoint (e : Extends E B G P) (hb : SimpleHomoplasy B)
    (new : E.network.origin E.leaf = newOrigin B G) (v : Fin n) :
    Disjoint (E.network.origin E.leaf) (E.network.origin (E.old v)) := by
  rw [new,e.origin]
  exact Disjoint.mono_right (hb.2.1 _) (unseen hb v)

lemma mutations (e : Extends E B G P) (hb : SimpleHomoplasy B)
    (new : E.network.origin E.leaf = newOrigin B G)
    (normal : P.card ≤ 1 → ∀ p ∈ P, B.mutated p = G \ newOrigin B G)
    (hybrid : 2 ≤ P.card → G \ newOrigin B G ⊆ P.biUnion B.mutated ∧
      ∀ p ∈ P, B.origin p ⊆ G) : MutationalAxioms E.network := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v
    rcases e.total v with rfl|⟨w,rfl⟩
    · rw [new,e.genome]
      exact sdiff_subset
    rw [e.mutated,e.origin]
    exact hb.2.1 _
  · intro v w ne
    rcases e.total v with rfl|⟨a,rfl⟩ <;> rcases e.total w with rfl|⟨b,rfl⟩
    · exact (ne rfl).elim
    · exact e.old_disjoint hb new b
    · exact (e.old_disjoint hb new a).symm
    rw [e.origin,e.origin]
    exact hb.2.2.1 _ _ (fun eq => ne (congrArg E.old eq))
  · rw [e.root_eq,e.mutated,hb.2.2.2.1]
  · rw [e.root_eq,e.origin,hb.2.2.2.2.1]
  · intro u v uv nv
    rcases e.total v with rfl|⟨b,rfl⟩
    · rcases e.total u with rfl|⟨a,rfl⟩
      · exact (no_child e.tip uv).elim
      rw [Normal,e.size_tip] at nv
      rw [e.mutated,e.genome,new,normal nv a ((e.enters _).mp uv)]
      exact (sdiff_union_self_eq_union.trans (union_eq_left.mpr sdiff_subset)).symm
    obtain ⟨a,rfl,ab⟩ := e.parent_old uv
    rw [e.mutated,e.mutated,e.origin]
    exact hb.2.2.2.2.2.1 _ _ ab ((e.normal_old _).mp nv)
  intro v hv
  rcases e.total v with rfl|⟨b,rfl⟩
  · rw [Hybrid,e.size_tip] at hv
    obtain ⟨cover,keep⟩ := hybrid hv
    constructor
    · rw [e.genome,new,e.tip_parents,e.mapped]
      ext i
      constructor
      · intro hi
        by_cases orig : i ∈ newOrigin B G
        · exact mem_union_left _ orig
        obtain ⟨a,ha,ia⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨hi,orig⟩))
        exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hi,ia⟩⟩)
      intro hi
      rcases mem_union.mp hi with orig|old
      · exact (mem_sdiff.mp orig).1
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp old
      exact (mem_inter.mp ha).1
    intro u uv
    rcases e.total u with rfl|⟨a,rfl⟩
    · exact (no_child e.tip uv).elim
    rw [e.origin,e.genome]
    exact keep a ((e.enters _).mp uv)
  have old := hb.2.2.2.2.2.2 b ((e.hybrid_old _).mp hv)
  constructor
  · rw [e.mutated,e.origin,e.parents,e.mapped]
    exact old.1
  intro u uv
  obtain ⟨a,rfl,ab⟩ := e.parent_old uv
  rw [e.origin,e.mutated]
  exact old.2 _ ab

end Extends

lemma can_attach (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (np : P.Nonempty) (size : P.card ≤ 2) (ok : Independent B P)
    (normal : P.card ≤ 1 → (newOrigin B G).Nonempty ∧ ∀ p ∈ P, B.mutated p = G \ newOrigin B G)
    (hybrid : 2 ≤ P.card → G \ newOrigin B G ⊆ P.biUnion B.mutated ∧
      ∀ p ∈ P, B.origin p ⊆ G) : CanAttach B G P := by
  obtain ⟨e,new⟩ := insertTip_extends B G P
  refine ⟨_,e,⟨e.graph hb.1 np ok,e.mutations hb new (fun h => (normal h).2) hybrid⟩,
    e.old_normal hpos ?_,e.at_most hk size⟩
  intro h
  rw [Normal,e.size_tip] at h
  rw [new]
  exact (normal h).1

end CharacterAnchors
