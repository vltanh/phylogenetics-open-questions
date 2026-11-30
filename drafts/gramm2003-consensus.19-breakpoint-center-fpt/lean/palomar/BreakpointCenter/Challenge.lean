import Mathlib

namespace BreakpointCenter
variable {E : Type*} [DecidableEq E]

def gap (P T : Finset E) : ℕ := (P \ T).card
def candidate (R D F : Finset E) : Finset E := (R \ D) ∪ F
def live (R D F T : Finset E) : Prop :=
  D ⊆ R \ T ∧ F ⊆ T \ R

theorem gap_triangle (P Q T : Finset E) :
    gap P T ≤ gap P Q + gap Q T := by
  sorry

theorem degree_branch (K R D F O T : Finset E)
    (hl : live R D F T) (hO : O ⊆ K ∪ candidate R D F)
    (hbad : ¬ O ⊆ K ∪ T) :
    ∃ e ∈ O ∩ (R \ D), e ∉ T := by
  sorry

theorem cycle_budget (R D F T : Finset E) {c : ℕ}
    (C : Fin c → Finset E) (hl : live R D F T)
    (hC : ∀ i, C i ⊆ R \ D)
    (hp : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hm : ∀ i, ∃ e ∈ C i, e ∉ T) :
    D.card + c ≤ gap R T := by
  sorry

theorem completion_bound (P S W T : Finset E)
    (h : S \ W ⊆ T) :
    gap P T ≤ gap P S + W.card := by
  sorry

theorem cycle_branch (P R D F T : Finset E) {c d : ℕ}
    (C : Fin c → Finset E) (hl : live R D F T)
    (hC : ∀ i, C i ⊆ R \ D)
    (hp : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hm : ∀ i, ∃ e ∈ C i, e ∉ T)
    (hgood : gap P T ≤ d)
    (hbad : d < gap P (candidate R D F) + c) :
    (∃ e ∈ P \ R, e ∉ F ∧ e ∈ T) ∨
    (∃ i, ∃ e ∈ C i, e ∉ P ∧ e ∉ T) := by
  sorry

theorem budget_depth (R D F T : Finset E) (d : ℕ)
    (hl : live R D F T) (hr : gap R T ≤ d) (ht : gap T R ≤ d) :
    D.card + F.card ≤ 2 * d := by
  sorry

end BreakpointCenter
