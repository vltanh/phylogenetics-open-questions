module

public import CharacterAnchors.Anchors

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {x p q : Fin n} {i : ℕ}

lemma inherited_parent (h : SimpleHomoplasy N) (hl : Leaf N x) (hi : i ∈ inherited N x) :
    ∃ y, Arc N y x ∧ i ∈ N.mutated y := by
  rw [inherited,privateSet h hl,mem_sdiff] at hi
  exact (fallback h hi.1).resolve_left hi.2

lemma parent_data (h : SimpleHomoplasy N) (hl : Leaf N x) (px : Arc N p x)
    (i : ℕ) (hp : i ∈ N.mutated p) (hx : i ∈ N.mutated x) : i ∈ inherited N x := by
  rw [inherited,privateSet h hl,mem_sdiff]
  exact ⟨hx,fun o => origin_exclusive h o px hp⟩

lemma pair_parents (hk : AtMostTwo N) (ne : p ≠ q) (px : Arc N p x) (qx : Arc N q x) :
    Hybrid N x ∧ Parents N x = {p,q} := by
  have sub : ({p,q} : Finset (Fin n)) ⊆ Parents N x := by
    simp [insert_subset_iff,px,qx]
  have card : ({p,q} : Finset (Fin n)).card = 2 := by simp [ne]
  exact ⟨le_trans card.ge (card_le_card sub), (eq_of_subset_of_card_le sub (le_trans (hk x) card.ge)).symm⟩

theorem soleCarrierForces {n : ℕ} {N : Network n} {x p : Fin n}
    {Y : Finset (Fin n)} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hpool : ParentPool N x Y)
    (hc : SoleCarrier N x Y p i) :
    Arc N p x := by
  obtain ⟨u,e,hi⟩ := inherited_parent hn hx hc.1
  have hy := hpool.2.2 (parent_iff.mpr e)
  have claim : u ∈ support N i ∩ Y := mem_inter.mpr
    ⟨mem_support.mpr ⟨hpool.1 hy,hi⟩,hy⟩
  rw [hc.2,mem_singleton] at claim
  exact claim ▸ e

theorem twoSoleCarriers {n : ℕ} {N : Network n} {x p q : Fin n}
    {Y : Finset (Fin n)} {i j : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hpool : ParentPool N x Y)
    (hk : AtMostTwo N) (hne : p ≠ q)
    (hp : SoleCarrier N x Y p i) (hq : SoleCarrier N x Y q j) :
    Hybrid N x ∧ Parents N x = {p, q} := by
  exact pair_parents hk hne (soleCarrierForces hn hx hpool hp) (soleCarrierForces hn hx hpool hq)

theorem normalLeafData {n : ℕ} {N : Network n} {x p : Fin n}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (hn : Normal N x) (px : Arc N p x) :
    N.mutated p = inherited N x := by
  ext i
  constructor
  · intro hi
    apply parent_data h hl px i hi
    rw [h.2.2.2.2.2.1 _ _ px hn]
    exact mem_union_left _ hi
  intro hi
  obtain ⟨u,e,hu⟩ := inherited_parent h hl hi
  exact (normal_unique hn e px) ▸ hu

theorem hybridCoverage {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (e : Parents N x = {p,q}) :
    inherited N x ⊆ N.mutated p ∪ N.mutated q := by
  intro i hi
  obtain ⟨u,ux,hu⟩ := inherited_parent h hl hi
  have mem := parent_iff.mpr ux
  rw [e,mem_insert,mem_singleton] at mem
  rcases mem with eq | eq
  · exact mem_union_left _ (eq ▸ hu)
  exact mem_union_right _ (eq ▸ hu)

theorem completeCandidates {n : ℕ} {N : Network n} {x : Fin n} {Y : Finset (Fin n)}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (hne : x ≠ N.root)
    (hk : AtMostTwo N) (hpos : PositiveNormals N) (pool : ParentPool N x Y) :
    (∃ p ∈ Y, normalCandidate N x p ∧ Parents N x = {p}) ∨
    ∃ p ∈ Y, ∃ q ∈ Y, pairCandidate N x p q ∧ Parents N x = {p,q} := by
  rcases (h.1.1 x).1.cases_tail with e | ⟨p,_,px⟩
  · exact (hne e).elim
  have hp := parent_iff.mpr px
  by_cases hn : Normal N x
  · refine .inl ⟨p,pool.2.2 hp,⟨?_,normalLeafData h hl hn px⟩,?_⟩
    · rw [privateSet h hl]
      exact hpos _ hne hn
    exact eq_singleton_iff_unique_mem.mpr ⟨hp,fun _ hy => card_le_one_iff.mp hn hy hp⟩
  obtain ⟨q,qx,ne⟩ := parent_pair (Nat.lt_of_not_ge hn) px
  have eq := (pair_parents hk ne.symm px qx).2
  exact .inr ⟨p,pool.2.2 hp,q,pool.2.2 (parent_iff.mpr qx),⟨ne.symm,hybridCoverage h hl eq⟩,eq⟩

theorem differentAnchors {n : ℕ} {N : Network n} {x p q : Fin n} {i j : ℕ}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (hh : Hybrid N x)
    (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (pi : support N i = {x,p}) (qj : support N j = {x,q}) :
    ∃ u v, u ≠ v ∧ Arc N u x ∧ Arc N v x ∧ NormalPath N u p ∧ NormalPath N v q ∧
      i ∈ N.origin u ∧ j ∈ N.origin v := by
  obtain ⟨u,ou,ux,up⟩ := pairsAnchor h hl hh xp pi
  obtain ⟨v,ov,vx,vq⟩ := pairsAnchor h hl hh xq qj
  refine ⟨u,v,?_,ux,vx,up,vq,ou,ov⟩
  rintro rfl
  have mem := mem_support.mpr ⟨(pair_mem pi).2.1,passed h up (h.2.1 _ ov)⟩
  rw [qj,mem_insert,mem_singleton] at mem
  exact pq (mem.resolve_left xp.symm)

end CharacterAnchors
