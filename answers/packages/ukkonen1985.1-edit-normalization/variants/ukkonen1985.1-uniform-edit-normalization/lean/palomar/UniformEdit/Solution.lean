module

public import UniformEdit.Main

@[expose] public section

namespace UniformEditChallenge

open UniformEdit

theorem uniform_cost_characterization {α : Type*} {w : Costs}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ (x y : List α), restrictedDistance w x y = unrestrictedDistance w x y) ↔
      min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose := by
  exact UniformEdit.uniform_cost_characterization hw a b c hab hac hbc

theorem script_normalization {α : Type*} {w : Costs}
    (hw : w.Nonnegative)
    (hT : min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose)
    {x y : List α} {c : ℝ} (h : Script w x y c) :
    ∃ d, Alignment w x y d ∧ d ≤ c := by
  exact UniformEdit.Script.normalize hw hT h

theorem quantitative_gap {α : Type*} {w : Costs}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (2 * w.substitute) (w.insert + w.delete) - w.transpose ≤
      restrictedDistance w [a, b] [b, c, a] -
        unrestrictedDistance w [a, b] [b, c, a] := by
  exact UniformEdit.quantitative_gap hw a b c hab hac hbc

theorem witness_triangle_failure {α : Type*} {w : Costs}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : w.transpose < min (2 * w.substitute) (w.insert + w.delete)) :
    restrictedDistance w [a, b] [b, a] + restrictedDistance w [b, a] [b, c, a] <
      restrictedDistance w [a, b] [b, c, a] := by
  exact UniformEdit.witness_triangle_failure hw a b c hab hac hbc hT

end UniformEditChallenge
