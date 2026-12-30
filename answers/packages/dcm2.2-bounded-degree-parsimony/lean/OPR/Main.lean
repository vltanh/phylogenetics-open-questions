module

public import OPR.Semantic
public import OPR.Structural
public import OPR.Bounds
public import OPR.Budget

@[expose] public section

namespace OPR

variable {α β : Type}

theorem same_treeScore {t u : BTree (Taxon α)} (h : BTree.Same t u)
    (cs : List (Clause α)) : treeScore cs t = treeScore cs u := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := (h.map (character c)).fitch
    simp only [treeScore, List.map_cons, List.sum_cons] at ih ⊢
    rw [hc, ih]

/-- Every assignment has cost at least the sum of the Fitch scores. -/
theorem profile_lower {cs : List (Clause α)} {t : BTree (Taxon α)}
    (es : ProfileExtension cs t) : treeScore cs t ≤ es.cost := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have he := fitch_lower e
    simp only [treeScore, ProfileExtension.cost, List.map_cons, List.sum_cons] at *
    omega

/-- All sitewise optima can be achieved simultaneously on a fixed tree. -/
theorem profile_attains (cs : List (Clause α)) (t : BTree (Taxon α)) :
    ∃ es : ProfileExtension cs t, es.cost = treeScore cs t := by
  induction cs with
  | nil => exact ⟨.nil, rfl⟩
  | cons c cs ih =>
    obtain ⟨e, he⟩ := fitch_attains (t.map (character c))
    obtain ⟨es, hes⟩ := ih
    refine ⟨.cons e es, ?_⟩
    simp only [treeScore, ProfileExtension.cost, List.map_cons, List.sum_cons] at *
    omega

theorem profile_extension_budget_iff (cs : List (Clause α)) (t : BTree (Taxon α))
    (budget : Nat) :
    (∃ es : ProfileExtension cs t, es.cost ≤ budget) ↔ treeScore cs t ≤ budget := by
  constructor
  · rintro ⟨es, hes⟩
    exact Nat.le_trans (profile_lower es) hes
  · intro h
    obtain ⟨es, hes⟩ := profile_attains cs t
    exact ⟨es, by simpa [hes] using h⟩

/-- The exact optimization correspondence quantifies over all binary refinements. -/
theorem refinement_budget_iff [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
    (∃ t : BTree (Taxon α), Skeleton.Refines (skeleton vars) t ∧
      treeScore cs t ≤ profileBase vars cs + budget) := by
  rw [excess_budget_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨tree vars ρ, tree_refines vars ρ, hρ⟩
  · rintro ⟨t, ht, hscore⟩
    obtain ⟨ρ, hρ⟩ := all_refinements vars hn ht
    have heq : treeScore cs t = profileScore vars cs ρ := same_treeScore hρ cs
    rw [heq] at hscore
    exact ⟨ρ, hscore⟩

/-- Every CNF error budget is preserved exactly. -/
theorem sat_to_OPR [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
      OPRFeasible vars cs (profileBase vars cs + budget) := by
  simp only [OPRFeasible, profile_extension_budget_iff]
  exact refinement_budget_iff vars hn cs budget

/-- `thm:budget` Attaining the baseline is equivalent to satisfiability. -/
theorem satisfiable_iff_OPR [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) :
    (∃ a : α → Bool, ∀ c ∈ cs, clauseTrue vars c a = true) ↔
      OPRFeasible vars cs (profileBase vars cs) := by
  rw [satisfiable_iff_baseline]
  simp only [OPRFeasible, profile_extension_budget_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨tree vars ρ, tree_refines vars ρ, hρ⟩
  · rintro ⟨t, ht, hscore⟩
    obtain ⟨ρ, hρ⟩ := all_refinements vars hn ht
    have heq : treeScore cs t = profileScore vars cs ρ := same_treeScore hρ cs
    rw [heq] at hscore
    exact ⟨ρ, hscore⟩

end OPR
