module

public import GallCoverage.IdealDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

/-- `lem:witness` -/
theorem minimal_witness {X W R : Type*}
    (record : W → Finset X → R) (a b : W) (Y : Finset X)
    (ne : record a Y ≠ record b Y) : ∃ A ⊆ Y, witness record a b A := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases all : ∀ A ⊂ Y, record a A = record b A
    · exact ⟨Y,Subset.rfl,ne,all⟩
    push Not at all
    obtain ⟨B,hB,neq⟩ := all
    obtain ⟨A,ha,w⟩ := ih B hB neq
    exact ⟨A,ha.trans hB.1,w⟩

/-- `thm:ideal` -/
theorem ideal_criterion {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (proj : hereditary record) :
    identifies top aux record family ↔
      ∀ a b, aux a = aux b → top a ≠ top b →
        ∃ A, witness record a b A ∧ ∃ Y ∈ family, A ⊆ Y := by
  constructor
  · intro h a b he ne
    obtain ⟨Y,hy,diff⟩ : ∃ Y ∈ family, record a Y ≠ record b Y := by
      by_contra! h'
      exact ne (h a b he h')
    obtain ⟨A,ha,w⟩ := minimal_witness record a b Y diff
    exact ⟨A,w,Y,hy,ha⟩
  · intro h a b he eq
    by_contra ne
    obtain ⟨A,w,Y,hy,sub⟩ := h a b he ne
    exact w.1 (proj a b A Y sub (eq Y hy))

/-- `lem:transfer` -/
theorem width_transfer {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (family : Finset (Finset X)) (d : ℕ)
    (proj : hereditary record) (width : maxWitness top aux record taxa d)
    (cover : covers taxa family (min d taxa.card)) :
    identifies top aux record family := by
  intro a b he eq
  by_contra ne
  obtain ⟨A,ha,ca,diff⟩ := width a b he ne
  obtain ⟨B,sa,hb,cb⟩ := exists_subsuperset_card_eq ha
    (le_min ca (card_le_card ha)) (min_le_right ..)
  obtain ⟨Y,hy,sub⟩ := cover B hb cb
  exact diff (proj a b A Y (sa.trans sub) (eq Y hy))

/-- `lem:fibre` -/
theorem auxiliary_fibres {X W N G R Z : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (possible : W → Z → Prop)
    (common : ∀ a b, aux a = aux b → ∃ z, possible a z ∧ possible b z) :
    identifies (fun w : {p : W × Z // possible p.1 p.2} => top w.val.1)
      (fun w => (aux w.val.1,w.val.2)) (fun w => record w.val.1) family ↔
    identifies top aux record family := by
  constructor
  · intro h a b he eq
    obtain ⟨z,az,bz⟩ := common a b he
    exact h ⟨(a,z),az⟩ ⟨(b,z),bz⟩ (Prod.ext he rfl) eq
  · intro h a b he eq
    exact h _ _ (congrArg Prod.fst he) eq

/-- `thm:score` -/
theorem score_criterion {X W N G R S : Type*} [LinearOrder S]
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (score : G → N → S) (truth : W) :
    (∀ b, aux truth = aux b → (∀ Y ∈ family, record truth Y = record b Y) →
      score (aux truth) (top truth) ≤ score (aux truth) (top b) → top truth = top b) ↔
    ∀ b, aux truth = aux b → top truth ≠ top b →
      score (aux truth) (top truth) ≤ score (aux truth) (top b) →
      ∃ Y ∈ family, record truth Y ≠ record b Y := by
  constructor
  · intro h b he ne le
    by_contra! eq
    exact ne (h b he eq le)
  · intro h b he eq le
    by_contra ne
    obtain ⟨Y,hy,diff⟩ := h b he ne le
    exact diff (eq Y hy)

end GallCoverageProof
