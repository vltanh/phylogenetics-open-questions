module

public import QuintetAmalgamation.QuartetDefs

@[expose] public section

noncomputable section

/-!
Exact quartet representability of scores on the 15 unrooted binary quintets.

Canonical order: first the singleton taxon 0,...,4; then the three lexicographic
pairings of the remaining four taxa.  A row is a quintet; a column is the quartet
on the four taxa other than its singleton index.  The same order indexes both.
The finite deletion check below connects the explicit linear algebra to actual
quintet restrictions.
-/

namespace QuintetAmalgamation.QuartetReduction

open scoped BigOperators

/-- Deleting a leaf and suppressing its degree-two neighbour.  If the singleton
is deleted the two cherries remain; if a cherry leaf is deleted its partner and
the former singleton form the new cherry. -/

def Displays (i j : Fin 15) : Prop := restrictQuartet i (center j) = quartet j

/-- Exhaustive finite verification of the semantic deletion table. -/
theorem displays_iff_neighbors (i j : Fin 15) :
    Displays i j ↔
      j = neighbors i 0 ∨ j = neighbors i 1 ∨ j = neighbors i 2 ∨
      j = neighbors i 3 ∨ j = neighbors i 4 := by
  unfold Displays
  fin_cases i <;> fin_cases j <;> decide

theorem incidence_semantics (i j : Fin 15) :
    incidence i j = if restrictQuartet i (center j) = quartet j then 1 else 0 := by
  unfold incidence
  by_cases h : restrictQuartet i (center j) = quartet j
  · rw [ite_eq_left ((displays_iff_neighbors i j).mp h), ite_eq_left h]
  · have hn := fun hs => h ((displays_iff_neighbors i j).mpr hs)
    rw [ite_eq_right hn, ite_eq_right h]

/-- Summing the five quartet weights displayed by a candidate quintet. -/

theorem transfer_eq_mulVec (a : Scores) : transfer a = incidence.mulVec a := by
  funext i
  fin_cases i <;>
    norm_num [transfer, incidence, neighbors, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem incidence_symmetric : incidence.transpose = incidence := by
  ext i j
  have hs :
      (i = neighbors j 0 ∨ i = neighbors j 1 ∨ i = neighbors j 2 ∨
        i = neighbors j 3 ∨ i = neighbors j 4) ↔
      (j = neighbors i 0 ∨ j = neighbors i 1 ∨ j = neighbors i 2 ∨
        j = neighbors i 3 ∨ j = neighbors i 4) := by
    fin_cases i <;> fin_cases j <;> decide
  simp only [Matrix.transpose_apply, incidence, hs]

def total (w : Scores) : ℝ := ∑ i, w i

/-- Each three-row center block uses every quartet column exactly once. -/
theorem blockSum_transfer (a : Scores) (c : Fin 5) :
    blockSum (transfer a) c = total a := by
  fin_cases c <;>
    norm_num [blockSum, transfer, neighbors, total, Fin.sum_univ_succ] <;> ring

/-- Coordinate form of `A² = 2A + 3I + J - B`, where `B` has five
three-by-three all-one diagonal blocks. -/
theorem transfer_twice (w : Scores) (i : Fin 15) :
    transfer (transfer w) i =
      2 * transfer w i + 3 * w i + total w - blockSum w (center i) := by
  fin_cases i <;>
    norm_num [transfer, neighbors, total, blockSum, center, word,
      Fin.sum_univ_succ] <;> ring

/-- A constructive quartet-weight representation for every balanced vector. -/

theorem transfer_inverse (w : Scores) (h : Balanced w) :
    transfer (inverse w) = w := by
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num [blockSum] at h1 h2 h3 h4
  funext i
  fin_cases i <;>
    norm_num [transfer, neighbors, inverse, blockSum] <;> linarith

/-- Exact necessity and sufficiency: four independent equal-center-sum
relations characterize all quartet-representable quintet score vectors. -/
theorem representable_iff_balanced (w : Scores) :
    (∃ a : Scores, transfer a = w) ↔ Balanced w := by
  constructor
  · rintro ⟨a, rfl⟩
    intro c
    rw [blockSum_transfer, blockSum_transfer]
  · intro h
    exact ⟨inverse w, transfer_inverse w h⟩

/-- A constant may be added separately to each missing-taxon quartet group. -/

theorem transfer_blockShift (a : Scores) (d : Fin 5 → ℝ) (i : Fin 15) :
    transfer (blockShift a d) i = transfer a i + ∑ c, d c := by
  fin_cases i <;>
    norm_num [transfer, blockShift, neighbors, center, word, Fin.sum_univ_succ] <;> ring

/-- An auxiliary, explicit choice of the minimum in each three-entry group. -/
def blockMinimum (a : Scores) : Fin 5 → ℝ :=
  ![min (a 0) (min (a 1) (a 2)), min (a 3) (min (a 4) (a 5)),
    min (a 6) (min (a 7) (a 8)), min (a 9) (min (a 10) (a 11)),
    min (a 12) (min (a 13) (a 14))]

theorem blockMinimum_le (a : Scores) (j : Fin 15) :
    blockMinimum a (center j) ≤ a j := by
  fin_cases j <;> simp [blockMinimum, center, word, min_le_iff]

/-- Constructive conversion to nonnegative quartet weights, with a common
additive change in every candidate score. Exact score equality need not survive. -/
theorem exists_nonnegative_shift (a : Scores) :
    ∃ d : Fin 5 → ℝ,
      (∀ j, 0 ≤ blockShift a d j) ∧
      ∀ i, transfer (blockShift a d) i = transfer a i + ∑ c, d c := by
  refine ⟨fun c => -blockMinimum a c, ?_, ?_⟩
  · intro j
    have hm := blockMinimum_le a j
    dsimp [blockShift]
    linarith
  · intro i
    exact transfer_blockShift a (fun c => -blockMinimum a c) i

/-- The four-dimensional kernel: block-constant vectors whose five constants
sum to zero, parametrized by their first four constants. -/
def kernelVector (u : Fin 4 → ℝ) : Scores :=
  ![u 0, u 0, u 0, u 1, u 1, u 1, u 2, u 2, u 2, u 3, u 3, u 3,
    -(u 0 + u 1 + u 2 + u 3), -(u 0 + u 1 + u 2 + u 3),
    -(u 0 + u 1 + u 2 + u 3)]

def kernelCoeff (a : Scores) : Fin 4 → ℝ := ![a 0, a 3, a 6, a 9]

theorem transfer_kernelVector (u : Fin 4 → ℝ) : transfer (kernelVector u) = 0 := by
  funext i
  fin_cases i <;> norm_num [transfer, neighbors, kernelVector] <;> ring

theorem kernel_reconstruct (a : Scores) (h : transfer a = 0) :
    kernelVector (kernelCoeff a) = a := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  have h8 := congrFun h 8
  have h9 := congrFun h 9
  have h10 := congrFun h 10
  have h11 := congrFun h 11
  have h12 := congrFun h 12
  have h13 := congrFun h 13
  have h14 := congrFun h 14
  norm_num [transfer, neighbors] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  funext i
  fin_cases i <;> norm_num [kernelVector, kernelCoeff] <;> linarith

def transferLinear : Scores →ₗ[ℝ] Scores where
  toFun := transfer
  map_add' a b := by
    funext i
    simp only [transfer, Pi.add_apply]
    ring
  map_smul' r a := by
    funext i
    simp only [transfer, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def kernelEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] LinearMap.ker transferLinear where
  toFun u := ⟨kernelVector u, transfer_kernelVector u⟩
  invFun a := kernelCoeff a.val
  left_inv u := by
    funext i
    fin_cases i <;> rfl
  right_inv a := by
    apply Subtype.ext
    exact kernel_reconstruct a.val a.property
  map_add' u v := by
    apply Subtype.ext
    change kernelVector (u + v) = kernelVector u + kernelVector v
    funext i
    fin_cases i <;> norm_num [kernelVector] <;> ring
  map_smul' r u := by
    apply Subtype.ext
    change kernelVector (r • u) = r • kernelVector u
    funext i
    fin_cases i <;> norm_num [kernelVector, smul_eq_mul] <;> ring

theorem transfer_rank : Module.finrank ℝ (LinearMap.range transferLinear) = 11 := by
  have hk : Module.finrank ℝ (LinearMap.ker transferLinear) = 4 := by
    simpa only [Module.finrank_fin_fun] using kernelEquiv.finrank_eq.symm
  have hn := transferLinear.finrank_range_add_finrank_ker
  rw [hk] at hn
  norm_num only [Scores, Module.finrank_fin_fun] at hn
  omega

theorem incidence_mulVecLin : incidence.mulVecLin = transferLinear := by
  apply LinearMap.ext
  intro a
  exact (transfer_eq_mulVec a).symm

theorem incidence_rank : incidence.rank = 11 := by
  rw [← Matrix.finrank_range_mulVecLin, incidence_mulVecLin]
  exact transfer_rank

/-- Actual expansion: each input quintet contributes its weight to its five
quartets (`Aᵀw`), and a candidate scores the five quartets it displays. -/

theorem expandedScores_eq (w : Scores) :
    expandedScores w = transfer (transfer w) := by
  unfold expandedScores
  rw [incidence_symmetric, ← transfer_eq_mulVec, ← transfer_eq_mulVec]

/-- Four unit-weight source observations: the four off-diagonal neighbors of
quintet zero. The five-quartet expansion uniquely chooses the absent quintet. -/

theorem counterexample_nonnegative (i : Fin 15) : 0 ≤ counterexample i := by
  fin_cases i <;> norm_num [counterexample]

theorem counterexample_direct_le_one (i : Fin 15) : counterexample i ≤ 1 := by
  fin_cases i <;> norm_num [counterexample]

theorem counterexample_direct_attains_one : counterexample 3 = 1 := by
  norm_num [counterexample]

theorem counterexample_direct_optimum :
    (∀ i, counterexample i ≤ 1) ∧ counterexample 3 = 1 :=
  ⟨counterexample_direct_le_one, counterexample_direct_attains_one⟩

theorem counterexample_expanded_values :
    expandedScores counterexample =
      ![12, 4, 4, 10, 5, 5, 10, 5, 5, 5, 5, 10, 5, 5, 10] := by
  rw [expandedScores_eq]
  funext i
  fin_cases i <;> norm_num [transfer, neighbors, counterexample]

theorem counterexample_expanded_unique (i : Fin 15) (h : i ≠ 0) :
    expandedScores counterexample i < expandedScores counterexample 0 := by
  rw [counterexample_expanded_values]
  fin_cases i <;> first | exact (h rfl).elim | norm_num

theorem counterexample_expanded_winner_zero : counterexample 0 = 0 := by
  norm_num [counterexample]

/-- Even exact optimization of the expanded quartet score gives no positive
multiplicative approximation guarantee for the intact quintet objective. -/
theorem counterexample_no_positive_approximation (ratio : ℝ) (hr : 0 < ratio)
    (chosen : Fin 15)
    (hmax : ∀ i, expandedScores counterexample i ≤ expandedScores counterexample chosen) :
    counterexample chosen < ratio * counterexample 3 := by
  have hc : chosen = 0 := by
    by_contra hn
    have hs := counterexample_expanded_unique chosen hn
    have hw := hmax 0
    linarith
  subst chosen
  simpa [counterexample] using hr

theorem counterexample_not_balanced : ¬ Balanced counterexample := by
  intro h
  have hb := h 1
  norm_num [blockSum, counterexample] at hb

end QuintetAmalgamation.QuartetReduction
