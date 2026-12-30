module

public import SpectralRecovery.SwitchData
public import SpectralRecovery.Contact

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

namespace Switch

open Lane

/-- `lem:switchgraph` Both dated networks are binary with an internal
cycle and ears. The property of having twin tree nodes separates them. -/
theorem graph_checks :
    check false = true ∧ check true = true ∧ twins false = true ∧ twins true = false ∧
    certificate false = true ∧ certificate true = true ∧
    (∀ g : Bool, ∀ i : Lane, routeWeight g i = 1/6) := by
  decide +kernel

theorem paired_involution : Function.Involutive flipPair := by
  intro p
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem paired_records (p : Lane × Lane) :
    records false p = records true (flipPair p) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

/-- `thm:switchedpair` The two chronological histories induce identical
laws for port assignments together with the entire pair coincidence record. -/
theorem pair_indistinguishable (f : (Bool × Bool) × List Bool → ℝ) :
    recordsLaw false f = recordsLaw true f := by
  unfold recordsLaw
  congr 1
  apply Fintype.sum_equiv (paired_involution.toPerm flipPair)
  intro p
  exact congrArg f (paired_records p)

theorem triple_involution : Function.Involutive flipTriple := by
  intro t
  rcases t with ⟨a,b,c⟩
  have h (d : Lane) : flip (flip d) = d := by cases d <;> rfl
  simp [flipTriple,h]

theorem triple_cases : ∀ t : Triple, balanced (exposure false t) (exposure true t)
    (exposure false (flipTriple t)) (exposure true (flipTriple t)) := by
  decide +kernel

theorem triple_comparison (t : Triple) (r : ℝ) :
    r ^ exposure true t + r ^ exposure true (flipTriple t) ≤
      r ^ exposure false t + r ^ exposure false (flipTriple t) := by
  rcases triple_cases t with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,add_comm]
  · rw [h₁,h₂,h₃,h₄]
    linarith [sq_nonneg (r^3-r^2)]
  rw [h₁,h₂,h₃,h₄]
  linarith [sq_nonneg (r^3-r^2)]

theorem sum_symmetry (g : Bool) (r : ℝ) :
    (∑ t : Triple, (r ^ exposure g t + r ^ exposure g (flipTriple t))) =
    432 * survival g r := by
  have h : (∑ t : Triple, r ^ exposure g (flipTriple t)) =
        ∑ t : Triple, r ^ exposure g t :=
    Equiv.sum_comp (triple_involution.toPerm flipTriple) (fun t => r ^ exposure g t)
  rw [Finset.sum_add_distrib,h,survival]
  ring

/-- `thm:switchedtriple` The probability of no coalescence through age seven
strictly separates the same networks with a third independently routed copy. -/
theorem triple_distinguishable (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    survival true r < survival false r := by
  have he : (∑ t : Triple, (r ^ exposure true t + r ^ exposure true (flipTriple t))) <
      ∑ t : Triple, (r ^ exposure false t + r ^ exposure false (flipTriple t)) := by
    apply Finset.sum_lt_sum (fun t _ => triple_comparison t r)
    refine ⟨(x,u,z), Finset.mem_univ _, ?_⟩
    change r^5 + r^5 < r^6 + r^4
    have hp := mul_pos (pow_pos hr 4) (sq_pos_of_pos (sub_pos.mpr hr'))
    linarith
  rw [sum_symmetry, sum_symmetry] at he
  linarith

end Switch

end
end SpectralRecovery
