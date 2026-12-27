module

public import CertOrient.Defs

set_option autoImplicit false

@[expose] public section

namespace CertOrientChallenge

open CertOrient

theorem one_probe_sound (P : Problem) (hP : Valid P) (p : Point)
    (hp : Interior P p) (a : Nat) (ha : a ∈ P.anchors)
    (y : ℝ) (hy : |y - score P p a| ≤ P.radius a) (d : Direction) :
    certifies P a y = some d → d = direction P p := by
  sorry

theorem guard_regions_laminar (P : Problem) (hP : Valid P) :
    ∀ a ∈ P.anchors, ∀ b ∈ P.anchors,
      Region P a ⊆ Region P b ∨ Region P b ⊆ Region P a ∨
      Disjoint (Region P a) (Region P b) := by
  sorry

theorem neutral_trace_requires_each_maximal_guard (P : Problem) (hP : Valid P)
    (policy : Policy) (budget : Nat) (hValid : ValidPolicy P policy)
    (hSound : Sound P policy budget) (hComplete : CompleteDownward P policy budget) :
    ∀ a, MaximalGuard P a →
      ∃ reply ∈ (run policy (Neutral P) budget []).2, Region P reply.1 = Region P a := by
  sorry

theorem optimal_panel_uses_largest_maximal_regions (P : Problem) (hP : Valid P)
    (targets : Targets) (hTargets : ValidTargets P targets) (budget : Nat) :
    ∃ panel : Finset Nat, panel.card ≤ budget ∧
      (∀ a ∈ panel, MaximalGuard P a) ∧
      (∀ a ∈ panel, ∀ b ∈ panel, Region P a = Region P b → a = b) ∧
      ∀ other : Finset Nat, other ⊆ P.anchors → other.card ≤ budget →
        PanelMass P targets other ≤ PanelMass P targets panel := by
  sorry

theorem adaptive_policy_cannot_exceed_best_panel (P : Problem) (hP : Valid P)
    (targets : Targets) (hTargets : ValidTargets P targets)
    (policy : Policy) (budget : Nat) (hValid : ValidPolicy P policy)
    (hSound : Sound P policy budget) :
    ∃ panel : Finset Nat, panel ⊆ P.anchors ∧ panel.card ≤ budget ∧
      ∃ rule, AllowedRule P rule ∧
        SuccessMass policy budget targets rule ≤ PanelMass P targets panel := by
  sorry

end CertOrientChallenge
