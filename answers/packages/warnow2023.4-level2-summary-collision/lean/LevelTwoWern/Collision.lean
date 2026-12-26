module
public import LevelTwoWern.Distinct
public import LevelTwoWern.Cycles
public import LevelTwoWern.GraftClades
public import LevelTwoWern.Gain
public import LevelTwoWern.Scaffold
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical


theorem graft_simple (N : Network) (hn : N = firstNet ∨ N = secondNet) (k : ℕ) :
    SimpleSuppression (graft N k) := by
  have root : ∀ i, (graft N i).root = 16 := by
    intro i
    induction i with
    | zero => rcases hn with rfl | rfl <;> rfl
    | succ i ih => exact ih
  induction k with
  | zero =>
    rcases hn with rfl|rfl <;>
      simp [SimpleSuppression,graft,firstNet,secondNet,exchange]
  | succ k ih =>
    intro e he p
    have hc : e ∈ (graft N k).contacts := he
    have small : e.1 < 17 ∧ e.2 < 17 := by
      have same : (graft N k).contacts = N.contacts := by
        clear ih p he hc
        induction k with
        | zero => rfl
        | succ k h => exact h
      rw [same] at hc
      rcases hn with rfl|rfl <;> simp [firstNet,secondNet] at hc <;>
        rcases hc with rfl|rfl <;> decide
    apply ih e hc
    rw [graft] at p
    change ((graft N k).root,e.1) ∈ (graftOne (graft N k) _ _).genetic ∧
      ((graft N k).root,e.2) ∈ (graftOne (graft N k) _ _).genetic at p
    rw [graft_arc,graft_arc,root] at p
    rw [root]
    rcases p with ⟨h|h|h,g|g|g⟩ <;> first | exact ⟨h.1,g.1⟩ | omega

theorem seven_port_collision :
    Valid firstNet ∧ Valid secondNet ∧ ExactLevelTwo firstNet ∧ ExactLevelTwo secondNet ∧
    GirthSix firstNet ∧ GirthSix secondNet ∧ ¬ UnrootedIso firstNet secondNet ∧
    Clades firstNet = Clades secondNet ∧ GainSets firstNet = GainSets secondNet ∧
    ∀ a b c d, Displays firstNet a b c d ↔ Displays secondNet a b c d := by
  obtain ⟨a,b,c,d⟩ := base_cycles
  exact ⟨base_valid.1,base_valid.2,a,b,c,d,graft_distinct 0,base_clades.1,base_clades.2,
    same_displays rfl base_clades.1⟩

/-- Grafting at the short port yields witnesses for every larger size. -/
theorem grafted_collision (k : ℕ) :
    let N := graft firstNet k
    let M := graft secondNet k
    N.leaves.card = 7 + k ∧ N.leaves = M.leaves ∧
    Valid N ∧ Valid M ∧ ExactLevelTwo N ∧ ExactLevelTwo M ∧
    GirthSix N ∧ GirthSix M ∧ ¬ UnrootedIso N M ∧ Clades N = Clades M ∧
    GainSets N = GainSets M ∧
    ∀ a b c d, Displays N a b c d ↔ Displays M a b c d := by
  have f := graft_valid firstNet (.inl rfl)
  have g := graft_valid secondNet (.inr rfl)
  obtain ⟨a,b⟩ := graft_cycles firstNet (.inl rfl) f k
  obtain ⟨c,d⟩ := graft_cycles secondNet (.inr rfl) g k
  obtain ⟨counts,labels⟩ := graft_labels k
  obtain ⟨clades,gains⟩ := graft_clades k
  exact ⟨counts,labels,(f k).1,(g k).1,a,c,b,d,graft_distinct k,clades,gains,
    same_displays labels clades⟩

theorem conditional_one_gain_collision :
    ∃ p q : JointGain, PositiveJointGain firstNet p ∧ PositiveJointGain secondNet q ∧
      ∀ C, ObservedGain firstNet p C = ObservedGain secondNet q C := by
  exact gain_collision base_clades.2

end LevelTwoWern
