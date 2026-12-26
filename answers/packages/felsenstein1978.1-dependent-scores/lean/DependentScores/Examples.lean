module
public import DependentScores.Patterns
public import DependentScores.Support
public import DependentScores.Quartet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

theorem triple_scores (a b c : Bool) :
    triple a b c + rootVote a b c =
      (if a ∨ b ∨ c then 1 else 0) + (rootVote a b c + rootVote a c b + rootVote b c a) ∧
    incompatible (triple a b c) + rootVote a b c =
      rootVote a b c + rootVote a c b + rootVote b c a := by
  cases a <;> cases b <;> cases c <;> decide

theorem triple_law (r q a b c : ℝ) :
    rootMass r q a b c true true false = (1-r)*(q+(1-q)*a*b)*(1-c) ∧
    rootMass r q a b c true false true = (1-r)*(1-q)*a*(1-b)*c ∧
    rootMass r q a b c false true true = (1-r)*(1-q)*(1-a)*b*c := by
  simp [rootMass,gain]
  ring

theorem multistate (k a b c d q : ℝ) (hk : 2 ≤ k) :
    contrast k a b c d q =
    q * (1-a-b-c-d+k/(k-1)*(a*c+b*d) + k*(k-2)/(k-1)^2*(a*b+a*d+b*c+c*d)
      - k^2*(k-2)/(k-1)^3*(a*b*c+a*b*d+a*c*d+b*c*d)
      + k^3*(k-2)/(k-1)^4*a*b*c*d) - (a-d)*(c-b)/(k-1) ∧
    (k-1)/k^2*fidelity k q*(fidelity k a-fidelity k b)*(fidelity k c-fidelity k d) =
      other k a b c d q := by
  have k0 : 0 < k := by linarith
  have k1 : 0 < k-1 := by linarith
  unfold contrast gap other fidelity
  constructor <;> field_simp <;> ring

theorem reversal :
    switchSign rootFirst rootSecond ∧
    switchSign (fun p => contrast 2 p 0.08 p 0.08 0.08) (fun p => other 2 p 0.08 p 0.08 0.08) ∧
    switchSign (fun p => contrast 4 p 0.04 p 0.04 0.04) (fun p => other 4 p 0.04 p 0.04 0.04) := by
  norm_num [switchSign,rootFirst,rootSecond,rootMass,gain,Fintype.sum_bool,
    contrast,gap,other,fidelity]

end DependentScores
