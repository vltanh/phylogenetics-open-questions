module

public import CriticalCensus.Expansion
public import CriticalCensus.Modulus
public import CriticalCensus.Boundary

@[expose] public noncomputable section

namespace CriticalCensus

/-- **Lemma 17** (`lem:threshold`). Spectral criterion for transfer from a closed set. -/
theorem transient_threshold {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ spectralBound (transientMatrix b M R) := by
  classical
  rw [census_criterion hb hM hne hR hF]
  constructor
  · exact fun h => Classical.byContradiction (fun e => h (transient_eigenvector hM e))
  · rintro hs ⟨u, hu, hn, hz, he⟩
    let T := transientMatrix b M R
    have ht (i j) : 0 ≤ T i j := by
      show 0 ≤ transientMatrix b M R i j
      unfold transientMatrix
      split
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (hM.1 _ _)
    have grow (i : Fin q) (hi : 0 < u i) : u i < T.mulVec u i := by
      have hni : i ∉ R := fun h => (ne_of_gt hi) (hz _ h)
      refine (he i hi).trans_eq ?_
      rw [Finset.mul_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ R
      · simp [hz j hj]
      · simp [T, transientMatrix, hj, hni, mul_assoc]
    let ratio : Fin q → ℝ := fun i => if 0 < u i then T.mulVec u i / u i else 2
    obtain ⟨a,ha⟩ := hn
    have hs' : (Finset.univ : Finset (Fin q)).Nonempty := ⟨a, Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ ratio hs'
    have hgt : 1 < ratio i := by
      unfold ratio
      split
      · rename_i h
        exact (one_lt_div h).mpr (grow i h)
      · norm_num
    refine expansion_excludes_disk ht hu ⟨a,ha⟩ hgt ?_ hs
    intro j
    rcases (hu j).eq_or_lt with h|h
    · rw [← h, mul_zero]
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ht _ k) (hu k)
    · have hl := hi j (Finset.mem_univ j)
      rw [show ratio j = T.mulVec u j / u j by simp [ratio,h]] at hl
      exact (le_div_iff₀ h).mp hl

end CriticalCensus
