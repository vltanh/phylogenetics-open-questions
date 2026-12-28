module

public import ReflectiveLevel.Stems

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}

lemma side_count [Fintype X] (b : Binary N) (cost : ReticulationCount N ≤ k)
    {q : X → Fin s} (g : Stems N.Arc N.root N.label q) :
    (region (First N.Arc q)).card ≤ sides k := by
  classical
  let spare := (univ.image q ∪ univ.image N.label)ᶜ
  have dis : Disjoint (univ.image q) (univ.image N.label) := by
    apply disjoint_left.mpr
    intro v h t
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨c,_,e⟩ := mem_image.mp t
    exact g.apart a c e.symm
  have size : spare.card ≤ 2*k := by
    have eq := vertexCount b
    dsimp only [spare]
    rw [card_compl,card_union_of_disjoint dis,card_image_of_injective _ g.different,
      card_image_of_injective _ g.inj,card_univ,Fintype.card_fin]
    omega
  let targets := spare.biUnion fun v => region (N.Arc v)
  have bound : targets.card ≤ spare.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun v _ => (outdeg_pred N v) ▸ (deg_bound b v).2.1)
  have joins_card : (joins N.Arc).card ≤ k := (mass_eq b).le.trans cost
  have hits : Set.MapsTo q (↑(region (First N.Arc q)))
      ↑(insert N.root (joins N.Arc ∪ targets)) := by
    intro i hi
    have f := mem_region.mp hi
    rcases (g.start (g.at_label i)).cases_tail with eq|⟨v,_,t⟩
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert.mpr
    right
    by_cases j : Join N.Arc (q i)
    · exact mem_union_left _ (mem_joins.mpr j)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨v,?_,mem_region.mpr t⟩
    apply mem_compl.mpr
    intro occurs
    rcases mem_union.mp occurs with h|h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact f a ⟨t,j⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact g.leaf _ _ t
  have r := (card_le_card_of_injOn q hits g.different.injOn).trans (card_insert_le _ _)
  have h := card_union_le (joins N.Arc) targets
  unfold sides
  omega

lemma many_to_one {W : Type} {f : X → W} {A : Finset X} {B : Finset W}
    (maps : ∀ i ∈ A, f i ∈ B) (n : ℕ) (big : B.card * n < A.card) :
    ∃ C : Finset X, C ⊆ A ∧ n < C.card ∧ ∀ i ∈ C, ∀ j ∈ C, f i = f j := by
  classical
  by_contra no
  have sub : A.image f ⊆ B := by
    intro w h
    obtain ⟨i,t,rfl⟩ := mem_image.mp h
    exact maps i t
  apply big.not_ge
  rw [Nat.mul_comm]
  refine le_trans (card_le_mul_card_image A n ?_) (Nat.mul_le_mul_left n (card_le_card sub))
  intro w _
  by_contra! bad
  exact no ⟨_,filter_subset _ _,bad,fun _ hi _ hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩

namespace Stems

variable [Fintype V] [Fintype X] (g : Stems E ρ L p)
include g

lemma far (i) : ∃ j, Chain E p i j ∧ ∀ x, Chain E p j x → x = j := by
  obtain ⟨j,h,m⟩ := exists_max_image (region (Chain E p i))
    (fun x => depth E (p x)) ⟨i,mem_region.mpr .refl⟩
  refine ⟨j,mem_region.mp h,?_⟩
  intro x e
  rcases e.cases_head with eq|⟨z,t,_⟩
  · exact eq.symm
  exact ((g.step_strict t).not_ge (m z (mem_region.mpr ((mem_region.mp h).tail t)))).elim

noncomputable def last (i : X) := (g.far (g.base i)).choose

lemma last_end (i) : ∀ x, Chain E p (g.last i) x → x = g.last i :=
  (g.far (g.base i)).choose_spec.2

lemma last_reaches (i) : Chain E p i (g.last i) := by
  rcases g.comparable (g.base_reaches i) (g.far (g.base i)).choose_spec.1 with h|h
  · exact h
  have e : i = g.last i := g.last_end i i h
  exact e ▸ (ReflTransGen.refl : Chain E p i i)

lemma last_eq (e : g.base i = g.base j) : g.last i = g.last j := by
  unfold last
  simp only [e]

lemma before_last {a b} (h : Stroke E p a b) : a ≠ g.last a :=
  fun e => (g.step_strict h).ne (congrArg (fun i => depth E (p i))
    (e.trans (g.last_end a b (e ▸ (show Chain E p a b from .single h))).symm))

end Stems

end ReflectiveLevel
