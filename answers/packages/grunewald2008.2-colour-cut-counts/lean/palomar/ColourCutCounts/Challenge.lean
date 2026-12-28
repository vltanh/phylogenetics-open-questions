import ColourCutCounts.Defs

open scoped BigOperators
open ColourCutCounts

namespace ColourCutCountsChallenge

noncomputable section

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem binary_display_iff_legal_cuts (q : Quartet X) (family : Finset (Finset X))
    (htree : ∀ S ∈ family, ∀ T ∈ family, splitCompatible S T)
    (hresolved : (∃ S ∈ family, separates q S) ∨
      (∃ S ∈ family, crosses S q.a q.b ∧ crosses S q.c q.d)) :
    (∃ S ∈ family, separates q S) ↔ ∀ S ∈ family, legal q S := by
  sorry

theorem crossed_colour_polynomial (q : Quartet X) (S : Finset X) :
    (crossedPolynomial q S = 0 ↔ legal q S) ∧
    (crossedPolynomial q S = 1 ↔ ¬legal q S) := by
  sorry

theorem rank_layer_counts_disjoint_joins (f : Finset X → ℤ) (S : Finset X)
    (hempty : f ∅ = 0) (_hsize : 2 ≤ S.card) :
    mobiusAt (layerProduct f S.card) S =
      ∑ A ∈ S.powerset, f A * f (S \ A) := by
  sorry

theorem enumerate_valid (allow : Finset X → Bool) (S : Finset X)
    (t : Hierarchy X) :
    t ∈ enumerate allow S.card S ↔ t.labels = S ∧ t.valid allow := by
  sorry

theorem ordered_count_split (allow : Finset X → Bool) (S : Finset X)
    (hsize : 2 ≤ S.card) :
    count allow S = (if allow S then
      ∑ A ∈ S.powerset.filter (fun A => A.Nonempty ∧ (S \ A).Nonempty),
        count allow A * count allow (S \ A) else 0) := by
  sorry

theorem orientation_bit_count (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2^k := by
  sorry

theorem transform_adjoint (U : Finset X) (sign : ℕ → ℤ) (f g : Finset X → ℤ) :
    (∑ S ∈ U.powerset, g S *
      ∑ A ∈ S.powerset, sign (S.card - A.card) * f A) =
    ∑ A ∈ U.powerset, f A *
      ∑ S ∈ U.powerset.filter (fun S => A ⊆ S),
        sign (S.card - A.card) * g S := by
  sorry

theorem cluster_occurs_at_most_once (allow : Finset X → Bool)
    (t : Hierarchy X) (S : Finset X) (ht : t.valid allow) :
    t.occurs S ≤ 1 := by
  sorry

theorem coefficient_counts_hierarchies (allow : Finset X → Bool) (S A : Finset X) :
    ((enumerate allow S.card S).map (fun t => t.occurs A)).sum =
      ((enumerate allow S.card S).filter (fun t => t.occurs A != 0)).length := by
  sorry

omit [DecidableEq X] in
theorem forced_splits_in_all_displayers {B T : Type*}
    (binaryDisplays : B → Prop) (displays : T → Prop)
    (refines : B → T → Prop) (splitsB : B → Finset (Finset X))
    (splitsT : T → Finset (Finset X))
    (hcomplete : ∀ t, displays t → ∀ S,
      (∀ b, refines b t → S ∈ splitsB b) → S ∈ splitsT t)
    (hdisplay : ∀ b t, displays t → refines b t → binaryDisplays b)
    (S : Finset X) (hforced : ∀ b, binaryDisplays b → S ∈ splitsB b)
    (t : T) (ht : displays t) :
    S ∈ splitsT t := by
  sorry

theorem count_preserved_by_bijection {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) :
    Fintype.card A = Fintype.card B ∧ (Fintype.card A = 1 ↔ Fintype.card B = 1) := by
  sorry

end

end ColourCutCountsChallenge
