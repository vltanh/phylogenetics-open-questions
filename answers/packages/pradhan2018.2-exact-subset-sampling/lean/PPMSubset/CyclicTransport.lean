import PPMSubset.Main
import PPMSubset.Cyclic
import PPMSubset.CyclicTransportDefs

open scoped BigOperators

namespace PPMSubset.Cyclic
noncomputable section

attribute [local instance] Classical.propDecidable

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {a : Option α → Finset α → Prop} {S : Finset α}

theorem compress_spec {j : β ↪ Option α} {p : α → Option α}
    (h : EncodedValid a S j p) (x : {x // x ∈ S}) :
    j (compress h x) = p x.val :=
  Classical.choose_spec (h.allowed x.val x.property)

theorem expand_compress {j : β ↪ Option α} {p : α → Option α}
    (h : EncodedValid a S j p) : expand S j (compress h) = p := by
  funext x
  by_cases hx : x ∈ S
  · simpa only [expand, dif_pos hx] using compress_spec h ⟨x, hx⟩
  · simp only [expand, dif_neg hx, h.normalized x hx]

theorem compress_expand (j : β ↪ Option α) (q : {x // x ∈ S} → β)
    (h : EncodedValid a S j (expand S j q)) : compress h = q := by
  funext x
  apply j.injective
  simpa only [expand, dif_pos x.property] using compress_spec h x

/-- The change of vertex type preserves each actual child set. -/
theorem expand_children (j : β ↪ Option α) (q : {x // x ∈ S} → β) (v : β) :
    Children S (expand S j q) (j v) =
      (PPMSubset.children q v).map (inclusion S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxS, hp⟩ := Finset.mem_filter.mp hx
    have hq : q ⟨x, hxS⟩ = v := j.injective (by
      simpa only [expand, dif_pos hxS] using hp)
    apply Finset.mem_map.mpr
    exact ⟨⟨x, hxS⟩, by simp [PPMSubset.children, hq], rfl⟩
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hx
    change y.val = x at hxy
    subst x
    apply Finset.mem_filter.mpr
    refine ⟨y.property, ?_⟩
    have hq : q y = v := (Finset.mem_filter.mp hy).2
    simpa only [expand, dif_pos y.property, hq]

theorem expand_valid (j : β ↪ Option α) (q : {x // x ∈ S} → β)
    (hq : FeasibleParent (liftedLocal a S j) q) :
    EncodedValid a S j (expand S j q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp [expand, hx]
  · intro x hx
    exact ⟨q ⟨x, hx⟩, by simp [expand, hx]⟩
  · intro v
    rw [expand_children]
    exact hq v

theorem compress_valid {j : β ↪ Option α} {p : α → Option α}
    (hp : EncodedValid a S j p) : FeasibleParent (liftedLocal a S j) (compress hp) := by
  intro v
  have he := expand_children j (compress hp) v
  rw [expand_compress hp] at he
  change a (j v) ((PPMSubset.children (compress hp) v).map (inclusion S))
  rw [← he]
  exact hp.admissible v

def encodingEquiv (j : β ↪ Option α) :
    {q : {x // x ∈ S} → β // FeasibleParent (liftedLocal a S j) q} ≃
      {p : α → Option α // EncodedValid a S j p} where
  toFun := fun q => ⟨expand S j q.val, expand_valid j q.val q.property⟩
  invFun := fun p => ⟨compress p.property, compress_valid p.property⟩
  left_inv := by
    intro q
    apply Subtype.ext
    exact compress_expand j q.val (expand_valid j q.val q.property)
  right_inv := by
    intro p
    apply Subtype.ext
    exact expand_compress p.property

theorem bvalid_iff_encoded (p : α → Option α) :
    BValid a S p ↔ EncodedValid a S (bEmbedding S) p := by
  constructor
  · intro hp
    refine ⟨hp.normalized, ?_, ?_⟩
    · intro x hx
      cases hpx : p x with
      | none => exact ⟨none, by first | rfl | exact hpx.symm⟩
      | some y => exact ⟨some ⟨y, hp.closed x hx y hpx⟩,
          by first | rfl | exact hpx.symm⟩
    · intro v
      cases v with
      | none => exact hp.root_admissible
      | some v => exact hp.admissible v.val v.property
  · intro hp
    refine ⟨?_, hp.normalized, ?_, ?_⟩
    · intro x hx y hxy
      obtain ⟨v, hv⟩ := hp.allowed x hx
      cases v with
      | none => exact ((show (none : Option α) ≠ some y by simp) (hv.trans hxy)).elim
      | some v =>
          have he : v.val = y := Option.some.inj (hv.trans hxy)
          simpa [← he] using v.property
    · intro v hv
      exact hp.admissible (some ⟨v, hv⟩)
    · exact hp.admissible none

theorem avalid_iff_encoded (p : α → Option α) :
    AValid a S p ↔ EncodedValid a S (aEmbedding S) p := by
  constructor
  · intro hp
    refine ⟨hp.normalized, ?_, ?_⟩
    · intro x hx
      cases hpx : p x with
      | none => exact False.elim (hp.no_root x hx hpx)
      | some y => exact ⟨⟨y, hp.closed x hx y hpx⟩,
          by first | rfl | exact hpx.symm⟩
    · intro v
      exact hp.admissible v.val v.property
  · intro hp
    refine ⟨?_, hp.normalized, ?_, ?_⟩
    · intro x hx y hxy
      obtain ⟨v, hv⟩ := hp.allowed x hx
      have he : v.val = y := Option.some.inj (hv.trans hxy)
      simpa [← he] using v.property
    · intro v hv
      exact hp.admissible ⟨v, hv⟩
    · intro x hx hpx
      obtain ⟨v, hv⟩ := hp.allowed x hx
      simp [aEmbedding, hpx] at hv

def bEncodingEquiv :
    BMaps a S ≃ {p : α → Option α // EncodedValid a S (bEmbedding S) p} where
  toFun := fun p => ⟨p.val, (bvalid_iff_encoded p.val).mp p.property⟩
  invFun := fun p => ⟨p.val, (bvalid_iff_encoded p.val).mpr p.property⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

def aEncodingEquiv :
    AMaps a S ≃ {p : α → Option α // EncodedValid a S (aEmbedding S) p} where
  toFun := fun p => ⟨p.val, (avalid_iff_encoded p.val).mp p.property⟩
  invFun := fun p => ⟨p.val, (avalid_iff_encoded p.val).mpr p.property⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

theorem BCount_parentCount :
    BCount a S = parentCount (liftedLocal a S (bEmbedding S)) := by
  exact Fintype.card_congr (bEncodingEquiv.trans (encodingEquiv (bEmbedding S)).symm)

theorem ACount_parentCount :
    ACount a S = parentCount (liftedLocal a S (aEmbedding S)) := by
  exact Fintype.card_congr (aEncodingEquiv.trans (encodingEquiv (aEmbedding S)).symm)

theorem BCount_mobius :
    (BCount a S : ℤ) = mobiusCount (liftedLocal a S (bEmbedding S)) := by
  rw [BCount_parentCount]
  exact parent_count_mobius _

theorem ACount_mobius :
    (ACount a S : ℤ) = mobiusCount (liftedLocal a S (aEmbedding S)) := by
  rw [ACount_parentCount]
  exact parent_count_mobius _

/-- Exact count-guided sampling for the actual cyclic-instance tree predicate. -/
theorem cyclic_self_reduction_uniform {n : ℕ}
    (a : Option (Fin n) → Finset (Fin n) → Prop)
    (p : Fin n → Option (Fin n))
    (hp : TreeValid a Finset.univ p) :
    (∏ k ∈ Finset.range n,
      (prefixCount (TreeValid a Finset.univ) p (k + 1) : ℚ) /
        prefixCount (TreeValid a Finset.univ) p k) =
      1 / (completions (TreeValid a Finset.univ) : ℚ) :=
  self_reduction_uniform (TreeValid a Finset.univ) p hp

end
end PPMSubset.Cyclic
