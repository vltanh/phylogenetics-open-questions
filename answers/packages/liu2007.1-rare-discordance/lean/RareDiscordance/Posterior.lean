module

public import RareDiscordance.PosteriorDefs
public import RareDiscordance.Truncation
public import RareDiscordance.Triples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance

variable {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `prop:posterior` Normalization at positive evidence gives a probability law. -/
theorem normalized_law (w : X → K) (hw : ∀ x, 0 ≤ w x) (he : 0 < ∑ x, w x) :
    ProbabilityVector (normalized w) := by
  refine ⟨fun x => div_nonneg (hw x) he.le, ?_⟩
  unfold normalized
  rw [← Finset.sum_div, div_self he.ne']

/-- `prop:posterior` Evidence bounds yield posterior coordinate intervals. -/
theorem posterior_bounds (w lo hi : X → K) (h₀ : ∀ x, 0 ≤ lo x)
    (hl : ∀ x, lo x ≤ w x) (hu : ∀ x, w x ≤ hi x) (he : 0 < ∑ x, lo x) (i : X) :
    lo i / (∑ j, hi j) ≤ normalized w i ∧ normalized w i ≤ hi i / (∑ j, lo j) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j
  have h' := Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j
  have hp := (h₀ i).trans (hl i)
  exact ⟨div_le_div₀ hp (hl i) (he.trans_le h) h', div_le_div₀ (hp.trans (hu i)) (hu i) he h⟩

/-- `prop:posterior` The discarded evidence controls posterior total variation. -/
theorem posterior_distance (w v : X → K) (h₀ : ∀ x, 0 ≤ v x)
    (hle : ∀ x, v x ≤ w x) (hv : 0 < ∑ x, v x)
    (T : K) (ht : ∑ x, (w x - v x) ≤ T) :
    distance (normalized w) (normalized v) ≤ T / ((∑ x, v x) + T) := by
  have ht₀ := (Finset.sum_nonneg fun x _ => sub_nonneg.mpr (hle x)).trans ht
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hle x
  have hw := hv.trans_le h
  let A := positiveSide (normalized w) (normalized v)
  rw [attaining_side _ _ (normalized_law _ (fun x => (h₀ x).trans (hle x)) hw)
    (normalized_law _ h₀ hv), mass, mass, ← Finset.sum_sub_distrib]
  have hs : ∑ x, (w x - v x) / (∑ y, w y) ≤ T / ((∑ x, v x) + T) := by
    rw [← Finset.sum_div, div_le_div_iff₀ hw (add_pos_of_pos_of_nonneg hv ht₀)]
    rw [Finset.sum_sub_distrib] at ht ⊢
    nlinarith [mul_le_mul_of_nonneg_left ht hv.le]
  calc
    _ ≤ ∑ x ∈ A, (w x - v x) / (∑ y, w y) := by
      apply Finset.sum_le_sum
      intro x _
      rw [sub_div]
      exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (h₀ x) hv h)
    _ ≤ _ := le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun x _ _ => div_nonneg (sub_nonneg.mpr (hle x)) hw.le)) hs

variable {m n : ℕ}

/-- `thm:collapse` A cap at the sample size retains all paths. -/
theorem full_evidence (p : Law m) (eps : ℚ) (a : Counts m) (ls : List (Likelihood m)) :
    boundedEvidence p eps ls a ls.length = ∑ z, flagMass p eps a ls z := by
  rw [integrated_count_expansion]
  exact Finset.sum_congr rfl fun z _ => ite_eq_left (count_bound z)

/-- `thm:collapse` Deleting a clean alternative marks the affected paths. -/
theorem marker_posterior (p : Law m) (eps : ℚ) (a : Counts m) (ls : List (Likelihood m))
    (i : Fin ls.length) :
    markerLikelihood p eps a ls i / boundedEvidence p eps ls a ls.length =
      mass (normalized (flagMass p eps a ls)) (atLocus i) := by
  rw [full_evidence, mass, atLocus, Finset.sum_filter, markerLikelihood, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z i = none
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]), zero_mul, zero_div,
      ite_eq_right (not_not.mpr h)]
  · have he (j : Fin ls.length) : ¬ (j = i ∧ z j = none) := by
      rintro ⟨rfl,he⟩
      exact h he
    simp only [he, ite_false, ite_eq_left h]
    rfl

/-- `thm:collapse` Summed flag probabilities give the posterior mean count. -/
theorem posterior_count (w : (Fin n → Option (Fin m)) → ℚ) :
    ∑ i, mass w (atLocus i) = ∑ z, w z * total (countFlags z) := by
  simp only [mass, atLocus, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [total, countFlags, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin m)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases z i <;> simp

end RareDiscordance
