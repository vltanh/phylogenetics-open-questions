import SBiX.Defs

namespace SBiX

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witness_bounds : ∀ a b, a ≠ b →
    (5 : ℚ) ≤ witness a b ∧ witness a b ≤ 9 := by decide

theorem witness_metric : StrictMetric witness := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro a b hab
    exact lt_of_lt_of_le (by decide : (0 : ℚ) < 5) (witness_bounds a b hab).1
  · intro a b c hab hbc hac
    exact lt_of_le_of_lt (witness_bounds a c hac).2
      (lt_of_lt_of_le (by decide : (9 : ℚ) < 5 + 5)
        (add_le_add (witness_bounds a b hab).1 (witness_bounds b c hbc).1))

theorem labelled : LeafLabelled t0 ∧ LeafLabelled t1 ∧
    LeafLabelled t2 ∧ LeafLabelled t3 := by decide

/-- Exact entries of the manuscript's certificate table. -/
theorem cost_change01 :
    cost witness 5 r0 (.leaf 1) (.leaf 0) (.leaf 2) -
      cost witness 5 r0 (.leaf 0) (.leaf 1) (.leaf 2) =
      -3527009699158331 / 1682347192489152000000000 := by decide

theorem cost_change12 :
    cost witness 5 l1 (.leaf 4) (.leaf 3) (.leaf 5) -
      cost witness 5 l1 (.leaf 3) (.leaf 4) (.leaf 5) =
      -68635703401192 / 2874146186173271484375 := by decide

theorem cost_change23 :
    cost witness 5 r1 (.leaf 0) (.leaf 1) (.leaf 2) -
      cost witness 5 r1 (.leaf 1) (.leaf 0) (.leaf 2) =
      -6124786620147397 / 841173596244576000000000 := by decide

theorem cost_change30 :
    cost witness 5 l0 (.leaf 3) (.leaf 4) (.leaf 5) -
      cost witness 5 l0 (.leaf 4) (.leaf 3) (.leaf 5) =
      -173069755306991 / 5748292372346542968750 := by decide

theorem improves01 : Improves witness 5 t0 t1 := by
  apply Improves.left (.leaf 0) (.leaf 1) (.leaf 2) r0
  decide

theorem improves12 : Improves witness 5 t1 t2 := by
  apply Improves.right (.leaf 3) (.leaf 4) (.leaf 5) l1
  decide

theorem improves23 : Improves witness 5 t2 t3 := by
  apply Improves.left (.leaf 1) (.leaf 0) (.leaf 2) r1
  decide

theorem improves30 : Improves witness 5 t3 t0 := by
  apply Improves.right (.leaf 4) (.leaf 3) (.leaf 5) l0
  decide

/-- A strict improvement cycle precludes even a weak one-way global potential. -/
theorem no_potential {β : Type*} [Preorder β] :
    ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential witness 5 F := by
  rintro ⟨F,hF⟩
  obtain ⟨h0,h1,h2,h3⟩ := labelled
  have h01 := hF t0 t1 h0 h1 improves01
  have h12 := hF t1 t2 h1 h2 improves12
  have h23 := hF t2 t3 h2 h3 improves23
  have h30 := hF t3 t0 h3 h0 improves30
  exact (lt_irrefl (F t0)) (lt_trans h30 (lt_trans h23 (lt_trans h12 h01)))

/-- The counterexample is a strict metric on six distinct labels. -/
theorem strict_metric_without_potential {β : Type*} [Preorder β] :
    ∃ d, StrictMetric d ∧ ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential d 5 F :=
  ⟨witness, witness_metric, no_potential⟩

end SBiX
