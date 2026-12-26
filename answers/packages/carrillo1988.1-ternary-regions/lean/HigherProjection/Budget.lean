module
public import HigherProjection.Defs
public section
namespace HigherProjection

/-- Each pair occurs in the exact binomial number of d-row projections. -/
theorem multiplicity {I} [DecidableEq I] (rows p : Finset I) (d : ℕ) (inside : p ⊆ rows)
    (pair : p.card=2) (two : 2 ≤ d) :
    ((rows.powersetCard d).filter (p ⊆ ·)).card = (rows.card-2).choose (d-2) := by
  simpa [pair] using Finset.card_filter_powersetCard_subset p rows d inside (by omega)

/-- The sum of projected costs is the covering multiplicity times the total pair cost. -/
theorem tally {I} [DecidableEq I] (rows : Finset I) (d : ℕ) (two : 2≤d)
    (pairs : Finset (Finset I)) (inside : ∀ p ∈ pairs, p ⊆ rows ∧ p.card=2)
    (c : Finset I → ℚ) :
    (∑ t ∈ rows.powersetCard d, part pairs c t) =
      ((rows.card-2).choose (d-2) : ℚ) * ∑ p ∈ pairs,c p := by
  classical
  unfold part
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.sum_filter]
  simp [multiplicity rows p d (inside p hp).1 (inside p hp).2 two]

/-- Carrillo-Lipman upper cap at every dimension d, in the minimization convention. -/
theorem cap {I} [DecidableEq I] (rows : Finset I) (d : ℕ) (two : 2≤d)
    (pairs : Finset (Finset I)) (inside : ∀ p ∈ pairs, p ⊆ rows ∧ p.card=2)
    (c lower : Finset I → ℚ) (U : ℚ) (hi : ∑ p ∈ pairs,c p ≤ U)
    (lo : ∀ t ∈ rows.powersetCard d, lower t ≤ part pairs c t)
    (target : Finset I) (mem : target ∈ rows.powersetCard d) :
    part pairs c target + ∑ t ∈ (rows.powersetCard d).erase target,lower t ≤
      ((rows.card-2).choose (d-2) : ℚ)*U := by
  calc
    _ ≤ part pairs c target + ∑ t ∈ (rows.powersetCard d).erase target,part pairs c t := by
      gcongr with t ht
      exact lo t (Finset.mem_of_mem_erase ht)
    _ = ∑ t ∈ rows.powersetCard d,part pairs c t := Finset.add_sum_erase _ _ mem
    _ = _ := tally rows d two pairs inside c
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

end HigherProjection
