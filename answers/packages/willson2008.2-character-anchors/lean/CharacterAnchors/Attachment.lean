module

public import CharacterAnchors.ExtendSites

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

theorem attachmentCriterion {n : ℕ} {B : Network n} {P : Finset (Fin n)} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B) :
    CanAttach B G P ↔ P.Nonempty ∧ P.card ≤ 2 ∧ Independent B P ∧
      (P.card ≤ 1 → (newOrigin B G).Nonempty ∧
        ∀ p ∈ P, B.mutated p = G \ newOrigin B G) ∧
      (2 ≤ P.card → G \ newOrigin B G ⊆ P.biUnion B.mutated ∧
        ∀ p ∈ P, B.origin p ⊆ G) := by
  refine ⟨?_, fun h => can_attach hb hpos hk h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  rintro ⟨E,e,h,pos,k⟩
  have fresh := e.fresh_tip h
  have nr : E.leaf ≠ E.network.root := by rw [e.root_eq];exact (e.old_ne _).symm
  have eq : inherited E.network E.leaf = G \ newOrigin B G := by
    rw [inherited,privateSet h e.tip,fresh,e.genome]
  refine ⟨?_,e.size_tip.symm.le.trans (k _),e.independent h.1,?_,?_⟩
  · rcases (h.1.1 E.leaf).1.cases_tail with bad | ⟨w,_,edge⟩
    · exact (nr bad).elim
    rcases e.total w with rfl | ⟨a,rfl⟩
    · exact (no_child e.tip edge).elim
    exact ⟨a,(e.enters _).mp edge⟩
  · intro h1
    have normal : Normal E.network E.leaf := e.size_tip.le.trans h1
    refine ⟨fresh ▸ pos _ nr normal,fun a ha => ?_⟩
    rw [← eq,← e.mutated]
    exact normalLeafData h e.tip normal ((e.enters _).mpr ha)
  intro h2
  constructor
  · intro i hi
    obtain ⟨w,edge,hw⟩ := inherited_parent h e.tip (eq.symm ▸ hi)
    rcases e.total w with rfl|⟨a,rfl⟩
    · exact (no_child e.tip edge).elim
    exact mem_biUnion.mpr ⟨a,(e.enters _).mp edge,e.mutated _ ▸ hw⟩
  intro p hp i hi
  rw [← e.genome]
  exact immediate h ((e.origin p).symm ▸ hi) ((e.enters _).mpr hp)

theorem singleAttachment {n : ℕ} {B : Network n} {p : Fin n} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (_hp : p ∈ B.observed) :
    CanAttach B G {p} ↔ (newOrigin B G).Nonempty ∧
      B.mutated p = G \ newOrigin B G := by
  rw [attachmentCriterion hb hpos hk]
  simp [Independent]

theorem pairAttachment {n : ℕ} {B : Network n} {p q : Fin n} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (_hp : p ∈ B.observed) (_hq : q ∈ B.observed) (hne : p ≠ q) :
    CanAttach B G {p, q} ↔
      G \ newOrigin B G ⊆ B.mutated p ∪ B.mutated q ∧
      B.origin p ∪ B.origin q ⊆ G ∧ ¬ Anc B p q ∧ ¬ Anc B q p := by
  rw [attachmentCriterion hb hpos hk]
  have antic : Independent B {p,q} ↔ ¬ Anc B p q ∧ ¬ Anc B q p := by
    simp [Independent,hne,hne.symm]
  simp [antic,hne,union_subset_iff,and_assoc,and_left_comm,and_comm]

end CharacterAnchors
