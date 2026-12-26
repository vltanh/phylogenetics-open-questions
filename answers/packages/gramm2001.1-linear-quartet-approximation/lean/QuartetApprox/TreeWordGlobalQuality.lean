module
public import QuartetApprox.TreeWordGlobalCertifiedSource
public import QuartetApprox.TreeWordGlobalHistory
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram

/-- Every valid comparison tree is covered by the original density split.
The low-error token is in the literal controller's complete history;
the high-error case uses the universal rooted-score bound. -/
theorem history_quality_target (ε : ℚ) (pos : 0<ε) (b R n : Nat) (hb : 2≤b) (hn : 2*b≤n)
    (coefficient : 8≤ε*b) (C : ℚ) (scale : 1/6≤ε*C) (rounding : 12*(b:ℚ)^2*C≤R)
    (data : Profile) (best target : Tree Nat) (valid : onLabels n target)
    (certified : ∀ token∈fullHistory b R n [],∀ bound : ℚ,
      Certifies b n data token bound → (score 3 n data best:ℚ)≤bound) :
    (score 3 n data best:ℚ)≤ε*n*score 3 n data target := by
  by_cases density : (score 3 n data target:ℚ)≤C*(n:ℚ)^2
  · obtain ⟨T,member,templateValid,count,countR,tuple,tupleMember,certificate⟩ :=
      source_certified ε pos b R n hb hn coefficient C rounding target valid data density
    have visited := source_history_complete b R n T (mem_templates T member templateValid) count countR tuple tupleMember
    exact certified ⟨T,count,tuple⟩ visited _ certificate
  · exact high_error_branch n (score 3 n data target) data best ε C pos (le_of_lt (lt_of_not_ge density)) scale

/-- Final code includes the actual output tree and unary score. Its quality
holds for every valid comparison tree, using any baseline carried by Code. -/
theorem code_quality (ε : ℚ) (pos : 0<ε) (b R n : Nat) (hb : 2≤b) (hn : 2*b≤n)
    (coefficient : 8≤ε*b) (C : ℚ) (scale : 1/6≤ε*C) (rounding : 12*(b:ℚ)^2*C≤R)
    (data : Profile) (baseline : ℚ) (regs : RegisterFile (registers b R))
    (code : Code b R (edgeCount b) n data baseline (fullHistory b R n []) regs) :
    ∃ best : Tree Nat,onLabels n best ∧
      regs (minimumSlot b R 32)=outputCode best ∧
      regs (minimumSlot b R 33)=TreeWordRelabel.unary (score 3 n data best) ∧
      ∀ target : Tree Nat,onLabels n target →
        (score 3 n data best:ℚ)≤ε*n*score 3 n data target := by
  obtain ⟨_env,best,valid,word,score,_baseline,certified⟩ := code
  exact ⟨best,valid,word,score,fun target ht =>
    history_quality_target ε pos b R n hb hn coefficient C scale rounding data best target ht certified⟩

theorem code_quality_max (ε : ℚ) (pos : 0<ε) (b R n : Nat) (hb : 2≤b) (hn : 2*b≤n)
    (coefficient : 8≤ε*b) (C : ℚ) (scale : 1/6≤ε*C) (rounding : 12*(b:ℚ)^2*C≤R)
    (data : Profile) (baseline : ℚ) (regs : RegisterFile (registers b R))
    (code : Code b R (edgeCount b) n data baseline (fullHistory b R n []) regs) :
    ∃ best : Tree Nat,onLabels n best ∧
      regs (minimumSlot b R 32)=outputCode best ∧
      regs (minimumSlot b R 33)=TreeWordRelabel.unary (score 3 n data best) ∧
      ∀ target : Tree Nat,onLabels n target →
        (score 3 n data best:ℚ)≤ max 1 (ε*n)*score 3 n data target := by
  obtain ⟨best,valid,word,score,quality⟩ := code_quality ε pos b R n hb hn coefficient C scale rounding data baseline regs code
  refine ⟨best,valid,word,score,?_⟩
  intro target ht
  exact (quality target ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end QuartetApprox.TreeWordGlobal
