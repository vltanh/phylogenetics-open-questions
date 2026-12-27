module
public import CompartmentProfiles.Blocks
public import CompartmentProfiles.Examples

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

lemma letter_min (v : Fin 3 → Bool) : finiteMinimum (fun t => hitCost t v) = excess v := by
  rw [ternary_min]
  have h : v = ![v 0,v 1,v 2] := by ext i; fin_cases i <;> rfl
  rw [h]
  generalize v 0 = a
  generalize v 1 = b
  generalize v 2 = c
  cases a <;> cases b <;> cases c <;> decide

/-- `many` The exact envelope factors into the excess number of ones in each block. -/
theorem block_factorization {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    blockEnvelope x = blockFloor k + ∑ i : Fin k, excess (fun j => x (i,j)) := by
  let v := fun i j => x (i,j)
  choose a ha using fun i => min_at (fun t => hitCost t (v i))
  refine le_antisymm ((min_le_at _ a).trans_eq ?_) (le_min_at _ fun b => ?_)
  · rw [external_profile hk]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    exact (ha i).symm.trans (letter_min (v i))
  · rw [external_profile hk]
    refine Nat.add_le_add_left (sum_le_sum fun i _ => ?_) _
    exact (letter_min (v i)).symm.le.trans (min_le_at _ (b i))

lemma indicator_excess (a : Fin 3) : excess (fun i => decide (i = a)) = 0 := by
  fin_cases a <;> decide

lemma common_excess (a b : Fin 3) :
    excess (fun i => decide (i = a) && decide (i = b)) = 0 := by
  fin_cases a <;> fin_cases b <;> decide

lemma joined_excess (a b : Fin 3) :
    excess (fun i => decide (i = a) || decide (i = b)) = if a ≠ b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- `obstruction` The join and meet of the designated words expose their Hamming distance. -/
theorem crossing_values {k : ℕ} (hk : 0 < k) (a b : Association k) :
    blockEnvelope (indicatorWord a) = blockFloor k ∧
    blockEnvelope (commonWord a b) = blockFloor k ∧
    blockEnvelope (joinedWord a b) = blockFloor k + dissimilarity a b := by
  simp only [block_factorization hk,commonWord,joinedWord,indicatorWord,
    common_excess,indicator_excess,joined_excess,dissimilarity,sum_const_zero,add_zero,
    sum_boole,Nat.cast_id,and_self]

lemma additive_crossing {k : ℕ} (c : ℝ) (u : BlockSite k → Bool → ℝ) (a b : Association k) :
    addClause c u (indicatorWord a) + addClause c u (indicatorWord b) =
      addClause c u (joinedWord a b) + addClause c u (commonWord a b) := by
  unfold addClause addSites
  rw [add_add_add_comm c _ c,add_add_add_comm c _ c,← sum_add_distrib,← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  unfold joinedWord commonWord
  cases indicatorWord a i <;> cases indicatorWord b i <;> simp [add_comm]

end CompartmentProfilesProof
