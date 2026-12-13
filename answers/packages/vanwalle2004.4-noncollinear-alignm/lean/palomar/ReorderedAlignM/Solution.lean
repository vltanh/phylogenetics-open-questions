import ReorderedAlignM.Defs

set_option autoImplicit false

namespace ReorderedAlignMChallenge

open ReorderedAlignM

open scoped BigOperators

theorem local_recurrence (w : Weight) (opening extension : ℚ) (first : StartRule)
    (G : Grid) (h : Recurrence w opening extension first G) (i j : ℕ) (op : Op) :
    Optimum (AffinePath w opening extension first i j op) (G i j op) := by
  sorry

theorem domain_assignment {α X Y : Type*} [DecidableEq α] [DecidableEq (X × Y)]
    (edge : α → DomainPair X Y) (w : α → ℚ) (W : DomainPair X Y → ℚ)
    (nonneg : ∀ p, 0 ≤ W p) (upper : ∀ a, w a ≤ W (edge a))
    (attain : ∀ p, 0 < W p → ∃ a, edge a = p ∧ w a = W p)
    (best : Finset (DomainPair X Y)) (matching : Assignment best)
    (maximum : ∀ S, Assignment S → Value W S ≤ Value W best) :
    (∃ S, ExactFamily edge S ∧ Value w S = Value W best) ∧
      (∀ S, ExactFamily edge S → Value w S ≤ Value W best) := by
  sorry

theorem distinct_row_maxima {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (W : X × Y → ℚ) (f : X ↪ Y) (positive : ∀ x, 0 < W (x, f x))
    (strict : ∀ x y, y ≠ f x → W (x, y) < W (x, f x))
    (S : Finset (X × Y)) (h : Assignment S)
    (ne : S ≠ (Finset.univ.image fun x => (x, f x))) :
    Value W S < Value W (Finset.univ.image fun x => (x, f x)) := by
  sorry

theorem replace_by_span_optima {α : Type*} [DecidableEq α] (block : α → Block)
    (replace : α → α) (same : ∀ a, SameSpans (block a) (block (replace a)))
    (valid : ∀ a, (block a).x.lo < (block a).x.hi)
    (better : ∀ a, (block a).score ≤ (block (replace a)).score)
    (S : Finset α) (h : Packing block S) :
    Packing block (S.image replace) ∧
      Value (fun a => (block a).score) S ≤ Value (fun a => (block a).score) (S.image replace) := by
  sorry

theorem projection_bound {α : Type*} (block : α → Block) (A S : Finset α)
    (sub : S ⊆ A) (h : Packing block S) (U V : ℚ)
    (hx : ∀ T, T ⊆ A → OneTrack (fun a => (block a).x) T →
      Value (fun a => (block a).score) T ≤ U)
    (hy : ∀ T, T ⊆ A → OneTrack (fun a => (block a).y) T →
      Value (fun a => (block a).score) T ≤ V) :
    Value (fun a => (block a).score) S ≤ min U V := by
  sorry

theorem unordered_columns {V R : Type*} (row : V → R) («matches» : V → V → Prop) :
    ResidueUnique row «matches» ↔ ∃ same : V → V → Prop,
      Equivalence same ∧ (∀ a b, «matches» a b → same a b) ∧
        (∀ a b, row a = row b → same a b → a = b) := by
  sorry

theorem ordered_columns {V R : Type*} [Fintype V]
    (row : V → R) («matches» next : V → V → Prop) :
    (ResidueUnique row «matches» ∧ Acyclic (ComponentOrder «matches» next)) ↔
      ∃ rank : V → ℕ, ColumnRank row «matches» next rank := by
  sorry

theorem joint_score_bound {I A : Type*} [Fintype I] (score : I → A → ℚ)
    (joint : (I → A) → Prop) (U : I → ℚ)
    (bound : ∀ f, joint f → ∀ i, score i (f i) ≤ U i)
    (chosen : I → A) (compatible : joint chosen) :
    (∑ i, score i (chosen i)) ≤ (∑ i, U i) ∧
      (∀ f, joint f → (∑ i, score i (f i)) ≤ (∑ i, U i)) := by
  sorry

end ReorderedAlignMChallenge
