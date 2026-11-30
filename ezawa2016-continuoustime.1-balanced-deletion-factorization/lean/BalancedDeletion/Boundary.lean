module

public import BalancedDeletion.Cycle

@[expose] public section
namespace BalancedDeletion

theorem cycle_pair_restriction (e : ℝ) :
    cycleRates e {0, 1} 0 = pairRates e Finset.univ 0 ∧
    cycleRates e {0, 1} 1 = pairRates e Finset.univ 1 ∧
    cycleRates e {0} 0 = pairRates e {0} 0 ∧
    cycleRates e {1} 1 = pairRates e {1} 1 := by
  norm_num [cycleRates, pairRates, Finset.univ_fin2]

theorem pair_initial (e : ℝ) (S : State 2) :
    pairLaw e 0 S = if S = Finset.univ then 1 else 0 := by
  rcases state_two_cases S with rfl | rfl | rfl | rfl
  all_goals norm_num [pairLaw, iidLaw, noEvent, localFactor, profile, Finset.univ_fin2]

theorem pair_forward (e : ℝ) : IsForwardSolution (pairRates e) (pairLaw e) := by
  constructor
  · exact pair_initial e
  · intro S t
    have hu := (iid_forward_of_balanced (unitRates 2) unit_balanced).2
    rcases state_two_cases S with rfl | rfl | rfl | rfl
    · have h := hu ∅ t
      convert h using 1 <;>
        norm_num [forward, outgoing, pairRates, pairLaw, unitRates, iidLaw, profile,
          Finset.compl_insert, Finset.univ_fin2] <;> ring
    · have h := (hu ({0} : State 2) t).const_mul (1 - e)
      convert h using 1 <;>
        norm_num [forward, outgoing, pairRates, pairLaw, unitRates, iidLaw, profile,
          Finset.compl_insert, Finset.univ_fin2] <;> ring
    · have h := (hu ({1} : State 2) t).const_mul (1 + e)
      convert h using 1 <;>
        norm_num [forward, outgoing, pairRates, pairLaw, unitRates, iidLaw, profile,
          Finset.compl_insert, Finset.univ_fin2] <;> ring
    · have h := hu ({0, 1} : State 2) t
      convert h using 1 <;>
        norm_num [forward, outgoing, pairRates, pairLaw, unitRates, iidLaw, profile,
          Finset.compl_insert, Finset.univ_fin2] <;> ring

theorem pair_factorization_gap (e t : ℝ) :
    pairLaw e t ∅ - pairLaw e t {0} * pairLaw e t {1} /
      pairLaw e t Finset.univ =
    noEvent 2 t * e ^ 2 * (localFactor t) ^ 2 := by
  have hn : noEvent 2 t ≠ 0 := Real.exp_ne_zero _
  norm_num [pairLaw, iidLaw, profile, Finset.univ_fin2]
  field_simp [hn]
  ring

theorem pair_factorization_fails (e t : ℝ) (he : e ≠ 0) (ht : 0 < t) :
    pairLaw e t ∅ ≠ pairLaw e t {0} * pairLaw e t {1} /
      pairLaw e t Finset.univ := by
  have hf : 0 < localFactor t := by
    unfold localFactor
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hn : 0 < noEvent 2 t := Real.exp_pos _
  have hp : 0 < noEvent 2 t * e ^ 2 * (localFactor t) ^ 2 :=
    mul_pos (mul_pos hn (sq_pos_of_ne_zero he)) (sq_pos_of_pos hf)
  have hgap := pair_factorization_gap e t
  intro h
  rw [h, sub_self] at hgap
  linarith

end BalancedDeletion
