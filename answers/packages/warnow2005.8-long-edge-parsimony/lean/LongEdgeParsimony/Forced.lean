module

public import LongEdgeParsimony.Guarded

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}

/-- A displayed split has a unique extension with at most one change. -/
theorem unique_extension {V : Type*} [DecidableEq V] [Fintype V]
    (T : LongEdgeParsimony.BinaryTree V) (s A B : V → Bool)
    (ha : Fits T s A) (hb : Fits T s B)
    (ha' : BitsCost T A ≤ 1) (hb' : BitsCost T B ≤ 1) :
    A = B := by
  let U := univ.filter (fun v => A v ≠ B v)
  have he : U ∩ Leaves T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v h
    obtain ⟨hu, hv⟩ := mem_inter.mp h
    exact (mem_filter.mp hu).2 ((ha v hv).trans (hb v hv).symm)
  have hs : Boundary T U ⊆ Boundary T (univ.filter fun v => A v = true) ∪
      Boundary T (univ.filter fun v => B v = true) := by
    intro e h
    have hm : e ∈ Edges T := (mem_filter.mp h).1
    rw [bits_boundary, bits_boundary]
    rw [boundary_iff _ _ _ hm] at h
    simp only [U, mem_filter, mem_univ, true_and] at h
    simp only [mem_union, mem_filter, hm, true_and]
    by_contra! hn
    apply h
    rw [hn.1, hn.2]
  have hbound := (card_le_card hs).trans (card_union_le _ _)
  unfold BitsCost at ha' hb'
  funext v
  by_contra hne
  have hp : U.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  have hcard := card_pos.mpr hp
  have hc := components_pos T U hp
  have hδ := boundary_identity T U
  rw [he, card_empty] at hδ
  omega

theorem split_forces (T : LongEdgeParsimony.BinaryTree V) (s : V → Bool)
    (e : Sym2 V) (h : IsSplitEdge T s e) (U : Finset V) (c : Bool)
    (hf : Fits T s (readBit U c)) (he : (Boundary T U).card = Minimum (BitsCost T) T s) :
    Boundary T U = {e} := by
  obtain ⟨A, hA, hδ⟩ := h
  have ha : BitsCost T A ≤ 1 := by rw [BitsCost, hδ, card_singleton]
  have hb : BitsCost T (readBit U c) ≤ 1 := by
    rw [BitsCost, read_boundary, he]
    exact (minimum_le _ _ _ _ hA).trans ha
  rw [unique_extension T s A _ hA hf ha hb, read_boundary] at hδ
  exact hδ

/-- Theorem 5. Saturation of the core feature scores suffices even with padding. -/
theorem saturated_split {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (A : V → Genome M) (hA : coreFit T D L A) (e : Sym2 V) (J : Finset (Fin b))
    (he : e ∈ Edges T) (hJ : ∀ i ∈ J, IsSplitEdge T (fun v => D v i) e)
    (hCost : ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i)) :
    J.card ≤ IDistance (A (ends e).1) (A (ends e).2) ∧
    2 * J.card ≤ BDistance (A (ends e).1) (A (ends e).2) := by
  have h : 2 * J.card ≤ BDistance (A (ends e).1) (A (ends e).2) := by
    apply changed_features L
    intro i hi a c
    apply (carries_change T A _ e he).mp
    rw [split_forces T _ _ (hJ i hi) _ c (feature_read T D L A hA i a c) (hCost i a c)]
    exact mem_singleton_self _
  have hi := h.trans (breakpoint_le_inversion _ _)
  exact ⟨by omega, h⟩

/-- Theorem 5. Copies of a displayed split force length in every optimum. -/
theorem forced_edges {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (hValid : ∀ x, WordOK (CoreWord L x)) (e : Sym2 V) (J : Finset (Fin b))
    (hEdge : e ∈ Edges T)
    (hSplit : ∀ i ∈ J, IsSplitEdge T (fun v => D v i) e)
    (_hUnique : ∀ i ∈ J, ∀ f, IsSplitEdge T (fun v => D v i) f → f = e)
    (A : V → Genome M)
    (hFit : Fits T (fun v => ⟨CoreWord L (D v), hValid (D v)⟩) A) :
    (ICost T A = BinaryMinimum T D →
      J.card ≤ IDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)) ∧
    (BCost T A = 2 * BinaryMinimum T D →
      2 * J.card ≤ BDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)) := by
  have ha := guarded_fit T D L hValid A hFit
  have hg := (guarded_scores T D L hValid).2.2 A hFit
  constructor
  · intro h
    exact (saturated_split T D L A ha e J hEdge hSplit (hg (.inl h))).1
  · intro h
    exact (saturated_split T D L A ha e J hEdge hSplit (hg (.inr h))).2

end LongEdgeParsimonyProof
