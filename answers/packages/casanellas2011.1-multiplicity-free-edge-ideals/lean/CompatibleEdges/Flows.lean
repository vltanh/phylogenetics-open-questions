import CompatibleEdges.Connectivity

universe v z
namespace CompatibleEdges

variable {G : Type v} [AddCommMonoid G]

mutual
  theorem leafData_completeT (t : Tree ℕ) (x : TConfig (List G) t) :
      leafDataT t (CompleteT t x) = x := by
    cases t with
    | node p f =>
      cases x with
      | mk l y =>
        simp only [CompleteT, leafDataT]
        rw [leafData_completeF f y]
  theorem leafData_completeF (f : Forest ℕ) (x : FConfig (List G) f) :
      leafDataF f (CompleteF f x) = x := by
    cases f with
    | nil => cases x; rfl
    | cons t f =>
      cases x with
      | mk y z =>
        simp only [CompleteF, leafDataF]
        rw [leafData_completeT t y, leafData_completeF f z]
end

mutual
  theorem complete_leafDataT (t : Tree ℕ) (x : TConfig (FlowCell G) t)
      (h : FlowValid t x) : CompleteT t (leafDataT t x) = x := by
    cases t with
    | node p f =>
      cases x with
      | mk c y =>
        have hf := complete_leafDataF f y h.2.1
        simp only [leafDataT, CompleteT]
        rw [hf]
        apply Prod.ext
        · apply FlowCell.ext
          · change c.leaves.sum + (colors FlowCell.incoming f y).sum = c.incoming
            rw [h.2.2]
            exact h.1.2.symm
          · exact h.2.2
          · rfl
        · rfl
  theorem complete_leafDataF (f : Forest ℕ) (x : FConfig (FlowCell G) f)
      (h : ValidF FlowCell.incoming FlowCell.outgoing flowAllowed f x) :
      CompleteF f (leafDataF f x) = x := by
    cases f with
    | nil => cases x; rfl
    | cons t f =>
      cases x with
      | mk y z =>
        simp only [leafDataF, CompleteF]
        rw [complete_leafDataT t y h.1, complete_leafDataF f z h.2]
end

mutual
  theorem complete_validT (t : Tree ℕ) (x : TConfig (List G) t)
      (h : LeafSizesT t x) : FlowValid t (CompleteT t x) := by
    cases t with
    | node p f =>
      exact ⟨⟨h.1, rfl⟩, complete_validF f x.2 h.2, rfl⟩
  theorem complete_validF (f : Forest ℕ) (x : FConfig (List G) f)
      (h : LeafSizesF f x) :
      ValidF FlowCell.incoming FlowCell.outgoing flowAllowed f (CompleteF f x) := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨complete_validT t x.1 h.1, complete_validF f x.2 h.2⟩
end

mutual
  theorem leafData_sizesT (t : Tree ℕ) (x : TConfig (FlowCell G) t)
      (h : FlowValid t x) : LeafSizesT t (leafDataT t x) := by
    cases t with
    | node p f => exact ⟨h.1.1, leafData_sizesF f x.2 h.2.1⟩
  theorem leafData_sizesF (f : Forest ℕ) (x : FConfig (FlowCell G) f)
      (h : ValidF FlowCell.incoming FlowCell.outgoing flowAllowed f x) :
      LeafSizesF f (leafDataF f x) := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨leafData_sizesT t x.1 h.1, leafData_sizesF f x.2 h.2⟩
end

mutual
  theorem complete_chargeT (t : Tree ℕ) (x : TConfig (List G) t) :
      (root (CompleteT t x)).incoming = leafSumT t x := by
    cases t with
    | node p f =>
      change x.1.sum + (colors FlowCell.incoming f (CompleteF f x.2)).sum =
        x.1.sum + leafSumF f x.2
      rw [complete_chargeF f x.2]
  theorem complete_chargeF (f : Forest ℕ) (x : FConfig (List G) f) :
      (colors FlowCell.incoming f (CompleteF f x)).sum = leafSumF f x := by
    cases f with
    | nil => rfl
    | cons t f =>
      change (root (CompleteT t x.1)).incoming +
        (colors FlowCell.incoming f (CompleteF f x.2)).sum =
        leafSumT t x.1 + leafSumF f x.2
      rw [complete_chargeT t x.1, complete_chargeF f x.2]
end

/-- Legal local flow configurations are uniquely determined by their actual
pendant taxon labels; completion and forgetting are inverse operations. -/
theorem flow_leaf_correspondence (t : Tree ℕ) :
    (∀ x : TConfig (List G) t, LeafSizesT t x →
      FlowValid t (CompleteT t x) ∧ leafDataT t (CompleteT t x) = x) ∧
    (∀ y : TConfig (FlowCell G) t, FlowValid t y →
      LeafSizesT t (leafDataT t y) ∧ CompleteT t (leafDataT t y) = y) := by
  constructor
  · intro x h; exact ⟨complete_validT t x h, leafData_completeT t x⟩
  · intro y h; exact ⟨leafData_sizesT t y h, complete_leafDataT t y h⟩

theorem flow_root_sum (t : Tree ℕ) (x : TConfig (FlowCell G) t) (h : FlowValid t x) :
    (root x).incoming = leafSumT t (leafDataT t x) := by
  have hc := complete_chargeT t (leafDataT t x)
  rw [complete_leafDataT t x h] at hc
  exact hc

theorem zero_root_iff_total (t : Tree ℕ) (x : TConfig (FlowCell G) t) (h : FlowValid t x) :
    (root x).incoming = 0 ↔ leafSumT t (leafDataT t x) = 0 := by
  rw [flow_root_sum t x h]

/-- Specialization to actual zero-sum Fourier flow tables, with arbitrary
number of rows and arbitrary vertex arity. -/
theorem flow_fiber_certificate {I : Type z} [Fintype I] [DecidableEq I]
    (t : Tree ℕ) (a b : I → TConfig (FlowCell G) t)
    (ha : ∀ i, FlowValid t (a i)) (hb : ∀ i, FlowValid t (b i))
    (_hza : ∀ i, (root (a i)).incoming = 0)
    (_hzb : ∀ i, (root (b i)).incoming = 0) :
    MarginsT t a b ↔ ∃ k ≤ (tNodes t - 1) * (Fintype.card I - 1),
      EdgeCertificate FlowCell.incoming t a b k :=
  tree_margin_iff_certificate FlowCell.incoming FlowCell.outgoing flowAllowed t a b ha hb

end CompatibleEdges
