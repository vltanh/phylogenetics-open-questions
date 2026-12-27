module
public import ParsimonyTies.Channels
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

namespace Pattern
variable (x : Pattern)

theorem conflict (y : Pattern) (ne : x.cross y ≠ 0) :
    x.side ≠ y.side ∧ x.key = y.key := by
  have det : x.cross y =
      (sign x.a * sign y.e - sign y.a * sign x.e) *
      (sign x.c * sign y.d - sign x.d * sign y.c) := by
    unfold cross
    ring
  rw [det] at ne
  have h : (x.c = x.d) ≠ (y.c = y.d) := by
    have n := right_ne_zero_of_mul ne
    generalize x.c = c, x.d = d, y.c = i, y.d = j at *
    cases c <;> cases d <;> cases i <;> cases j <;> norm_num [sign] at *
  have g : (x.a = x.e) ≠ (y.a = y.e) := by
    have n := left_ne_zero_of_mul ne
    generalize x.a = c, x.e = d, y.a = i, y.e = j at *
    cases c <;> cases d <;> cases i <;> cases j <;> norm_num [sign] at *
  have h' : ¬ (x.c = x.d ↔ y.c = y.d) := fun e => h (propext e)
  have g' : ¬ (x.a = x.e ↔ y.a = y.e) := fun e => g (propext e)
  refine ⟨by simpa [side] using h',?_⟩
  have g2 : ¬ (x.e = x.a ↔ y.e = y.a) := fun e => g' (eq_comm.trans (e.trans eq_comm))
  unfold key
  by_cases c : x.c = x.d <;> by_cases d : y.c = y.d <;>
    by_cases a : x.e = x.a <;> by_cases b : y.e = y.a <;>
      simp [c,d,a,b] at h' g2 ⊢

end Pattern

namespace Observations
variable (O : Observations n r)

theorem decode (x y : Column n r) (ne : O.pair x y ≠ 0) :
    ∃ u v, O.read x = some u ∧ O.read y = some v ∧ u.side ≠ v.side ∧ u.key = v.key := by
  cases a : O.read x with
  | none => simp [pair,contrast,entry,a] at ne
  | some u =>
    cases b : O.read y with
    | none => simp [pair,contrast,entry,b] at ne
    | some v =>
      refine ⟨u,v,rfl,rfl,u.conflict v ?_⟩
      simpa only [pair,contrast,entry,a,b,Pattern.cross] using ne

end Observations
end ParsimonyTies
