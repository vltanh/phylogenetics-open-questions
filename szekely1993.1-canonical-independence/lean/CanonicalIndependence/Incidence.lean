import CanonicalIndependence.Defs

noncomputable section
namespace CanonicalIndependence

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : NormalizedHadamard ι)

lemma twice_incidence (i j : ι) :
    2 * incidence H i j = (H.entry (some i) (some j) : ℚ) + 1 := by
  rcases H.signs (some i) (some j) with h | h <;> simp [incidence, h]

lemma signed_row_sum (i : ι) :
    ∑ j : ι, (H.entry (some i) (some j) : ℚ) = -1 := by
  have h := H.orthogonal (some i) none
  simp only [H.first_row, mul_one, Option.some_ne_none, ↓reduceIte,
    Fintype.sum_option, H.first_col] at h
  have hq : (1 : ℚ) + ∑ j : ι, (H.entry (some i) (some j) : ℚ) = 0 := by
    exact_mod_cast h
  linarith

/-- The row-sum identity, without division. -/
theorem incidence_row_sum (i : ι) :
    2 * ∑ j, incidence H i j = (Fintype.card (Option ι) : ℚ) - 2 := by
  calc
    2 * ∑ j, incidence H i j =
        ∑ j, ((H.entry (some i) (some j) : ℚ) + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => twice_incidence H i j)
    _ = (Fintype.card (Option ι) : ℚ) - 2 := by
      simp [Finset.sum_add_distrib, signed_row_sum, Fintype.card_option]
      ring

/-- The Gram identity `4 BBᵀ = N I + (N-4) J`. -/
theorem incidence_gram (i k : ι) :
    4 * ∑ j, incidence H i j * incidence H k j =
      (if i = k then (Fintype.card (Option ι) : ℚ) else 0) +
        (Fintype.card (Option ι) : ℚ) - 4 := by
  classical
  have hh := H.orthogonal (some i) (some k)
  simp only [Fintype.sum_option, H.first_col, one_mul, Option.some.injEq] at hh
  have hp : ∑ j : ι, (H.entry (some i) (some j) : ℚ) *
        (H.entry (some k) (some j) : ℚ) =
      (if i = k then (Fintype.card (Option ι) : ℚ) else 0) - 1 := by
    have hhq : (1 : ℚ) + ∑ j : ι, (H.entry (some i) (some j) : ℚ) *
        (H.entry (some k) (some j) : ℚ) =
        if i = k then (Fintype.card (Option ι) : ℚ) else 0 := by
      exact_mod_cast hh
    linarith
  have hab (j : ι) : 4 * (incidence H i j * incidence H k j) =
      (H.entry (some i) (some j) : ℚ) * (H.entry (some k) (some j) : ℚ) +
      (H.entry (some i) (some j) : ℚ) + (H.entry (some k) (some j) : ℚ) + 1 := by
    calc
      _ = (2 * incidence H i j) * (2 * incidence H k j) := by ring
      _ = ((H.entry (some i) (some j) : ℚ) + 1) *
          ((H.entry (some k) (some j) : ℚ) + 1) := by rw [twice_incidence, twice_incidence]
      _ = _ := by ring
  calc
    _ = ∑ j, ((H.entry (some i) (some j) : ℚ) *
          (H.entry (some k) (some j) : ℚ) +
          (H.entry (some i) (some j) : ℚ) + (H.entry (some k) (some j) : ℚ) + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hab j)
    _ = _ := by
      simp only [Finset.sum_add_distrib, hp, signed_row_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_option, Nat.cast_add, Nat.cast_one]
      ring

/-- An explicit denominator-free inverse certificate for the positive-incidence map. -/
theorem incidence_recovery (c : ι → ℚ) (i : ι) :
    (Fintype.card (Option ι) : ℚ) * ((Fintype.card (Option ι) : ℚ) - 2) * c i =
      4 * ((Fintype.card (Option ι) : ℚ) - 2) *
        (∑ j, incidence H i j * incidenceImage H c j) -
      2 * ((Fintype.card (Option ι) : ℚ) - 4) * ∑ j, incidenceImage H c j := by
  classical
  let N : ℚ := Fintype.card (Option ι)
  have hs : 2 * ∑ j, incidenceImage H c j = (N - 2) * ∑ k, c k := by
    calc
      _ = ∑ k, c k * (2 * ∑ j, incidence H k j) := by
        simp only [incidenceImage, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [incidence_row_sum]
        simp only [N, ← Finset.sum_mul]
        ring
  have ht : 4 * ∑ j, incidence H i j * incidenceImage H c j =
      N * c i + (N - 4) * ∑ k, c k := by
    calc
      _ = ∑ k, c k * (4 * ∑ j, incidence H i j * incidence H k j) := by
        simp only [incidenceImage, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ k, c k * ((if i = k then N else 0) + (N - 4)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [incidence_gram]
        dsimp [N]
        ring
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
        simp [← Finset.sum_mul, mul_comm]
  change N * (N - 2) * c i = _
  change N * (N - 2) * c i =
      4 * (N - 2) * (∑ j, incidence H i j * incidenceImage H c j) -
      2 * (N - 4) * ∑ j, incidenceImage H c j
  linear_combination -(N - 2) * ht + (N - 4) * hs

theorem incidence_injective (hN : Fintype.card (Option ι) ≠ 2) :
    Function.Injective (incidenceImage H) := by
  classical
  intro a b hab
  have hzero (j : ι) : incidenceImage H (fun k => a k - b k) j = 0 := by
    simp only [incidenceImage, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun hab j)
  have hpos : (Fintype.card (Option ι) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Option ι))
  have htwo : (Fintype.card (Option ι) : ℚ) - 2 ≠ 0 := by
    intro h
    apply hN
    exact_mod_cast (sub_eq_zero.mp h)
  funext i
  have h := incidence_recovery H (fun k => a k - b k) i
  simp only [hzero, mul_zero, Finset.sum_const_zero, sub_zero] at h
  have hh : a i - b i = 0 :=
    (mul_eq_zero.mp h).resolve_left (mul_ne_zero hpos htwo)
  exact sub_eq_zero.mp hh

@[simp] lemma plusExponent_none (i : ι) : plusExponent H i none = 1 := by
  simp [plusExponent, H.first_col]

@[simp] lemma minusExponent_none (i : ι) : minusExponent H i none = 0 := by
  simp [minusExponent, H.first_col]

@[simp] lemma plusExponent_some (i j : ι) :
    (plusExponent H i (some j) : ℚ) = incidence H i j := by
  simp [plusExponent, incidence]

/-- Distinct source monomials have distinct selected target monomials. -/
theorem exponentMap_injective (hN : Fintype.card (Option ι) ≠ 2) :
    Function.Injective (exponentMap H) := by
  classical
  intro a b hab
  have him : incidenceImage H (fun i => (a (some i) : ℚ)) =
      incidenceImage H (fun i => (b (some i) : ℚ)) := by
    funext j
    have hj := congrArg (fun u : Option ι →₀ ℕ => (u (some j) : ℚ)) hab
    simpa [exponentMap, leadingExponent, Finset.sum_apply', Fintype.sum_option,
      Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, incidenceImage] using hj
  have hsome : ∀ i, a (some i) = b (some i) := by
    have hh := incidence_injective H hN him
    intro i
    exact_mod_cast congrFun hh i
  have hnone : a none = b none := by
    have h0 := congrArg (fun u : Option ι →₀ ℕ => u none) hab
    simp only [exponentMap, leadingExponent, Finset.sum_apply', Fintype.sum_option,
      Finsupp.smul_apply, nsmul_eq_mul, plusExponent_none, mul_one,
      Finsupp.single_eq_same] at h0
    simp only [hsome] at h0
    omega
  ext i
  cases i with
  | none => exact hnone
  | some i => exact hsome i

end CanonicalIndependence
