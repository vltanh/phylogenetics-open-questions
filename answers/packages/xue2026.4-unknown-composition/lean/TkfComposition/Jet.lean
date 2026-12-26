import TkfComposition.Moments

open scoped BigOperators

namespace TkfComposition

theorem jet_cumulants_add (u v : Jet) :
    (Jet.mul u v).knn = u.knn + v.knn ∧
    (Jet.mul u v).knx = u.knx + v.knx ∧
    (Jet.mul u v).kxx = u.kxx + v.kxx := by
  dsimp [Jet.mul, Jet.knn, Jet.knx, Jet.kxx]
  constructor
  · ring
  constructor <;> ring

theorem geometric_inverse_jet (c p : ℝ) :
    Jet.mul (Jet.affine (-c) (-c * p)) (Jet.geometric c p) = Jet.unit := by
  apply Jet.ext <;> dsimp [Jet.mul, Jet.affine, Jet.geometric, Jet.unit] <;> ring

theorem family_jet (β c p u : ℝ) :
    (Jet.family β c p u).n = β ∧
    (Jet.family β c p u).x = u + c * p ∧
    (Jet.family β c p u).knn = c ^ 2 - h β c ^ 2 ∧
    (Jet.family β c p u).knx = c ^ 2 * p - h β c * u ∧
    (Jet.family β c p u).kxx = c ^ 2 * p ^ 2 - u ^ 2 := by
  dsimp [Jet.family, Jet.mul, Jet.affine, Jet.geometric, Jet.knn, Jet.knx, Jet.kxx, h]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem root_jet_moments {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    (rootJet i β c p d root).n = meanLength root.length β ∧
    (rootJet i β c p d root).x =
      meanCount root.length (countSymbol i root) β c p d ∧
    (rootJet i β c p d root).knn = secondLength root.length β c ∧
    (rootJet i β c p d root).knx =
      crossLength root.length (countSymbol i root) β c p d ∧
    (rootJet i β c p d root).kxx =
      secondCount root.length (countSymbol i root) β c p d := by
  induction root with
  | nil =>
      simp [rootJet, Jet.unit, Jet.knn, Jet.knx, Jet.kxx, meanLength,
        meanCount, secondLength, crossLength, secondCount, numeratorMean, countSymbol]
  | cons s ss ih =>
      rcases ih with ⟨hn, hx, hnn, hnx, hxx⟩
      by_cases hs : s = i
      · have hf := family_jet β c p (slopeOne β c p d)
        have hj := jet_cumulants_add
          (Jet.family β c p (slopeOne β c p d)) (rootJet i β c p d ss)
        simp only [rootJet, if_pos hs, List.length_cons, countSymbol, if_pos hs,
          Nat.cast_add, Nat.cast_one]
        constructor
        · change (Jet.family β c p (slopeOne β c p d)).n +
              (rootJet i β c p d ss).n = _
          rw [hf.1, hn]
          unfold meanLength
          ring
        constructor
        · change (Jet.family β c p (slopeOne β c p d)).x +
              (rootJet i β c p d ss).x = _
          rw [hf.2.1, hx]
          unfold meanCount numeratorMean
          ring
        constructor
        · rw [hj.1, hf.2.2.1, hnn]
          unfold secondLength
          ring
        constructor
        · rw [hj.2.1, hf.2.2.2.1, hnx]
          unfold crossLength numeratorMean
          ring
        · rw [hj.2.2, hf.2.2.2.2, hxx]
          unfold secondCount
          ring
      · have hf := family_jet β c p (slopeZero β c p d)
        have hj := jet_cumulants_add
          (Jet.family β c p (slopeZero β c p d)) (rootJet i β c p d ss)
        simp only [rootJet, if_neg hs, List.length_cons, countSymbol, if_neg hs,
          Nat.zero_add, Nat.cast_add, Nat.cast_one]
        constructor
        · change (Jet.family β c p (slopeZero β c p d)).n +
              (rootJet i β c p d ss).n = _
          rw [hf.1, hn]
          unfold meanLength
          ring
        constructor
        · change (Jet.family β c p (slopeZero β c p d)).x +
              (rootJet i β c p d ss).x = _
          rw [hf.2.1, hx]
          unfold meanCount numeratorMean
          ring
        constructor
        · rw [hj.1, hf.2.2.1, hnn]
          unfold secondLength
          ring
        constructor
        · rw [hj.2.1, hf.2.2.2.1, hnx]
          unfold crossLength numeratorMean
          ring
        · rw [hj.2.2, hf.2.2.2.2, hxx]
          unfold secondCount
          ring

theorem family_backward_identity (birth μ ν β c d r z : ℝ)
    (hden : 1 - c * (r - 1) ≠ 0) :
    familyDerivative birth μ ν β c d r z =
      μ * (1 - familyPgf β c d r z) +
      ν * (meanFamilyPgf β c r - familyPgf β c d r z) +
      birth * familyPgf β c d r z * (meanFamilyPgf β c r - 1) := by
  unfold familyDerivative familyPgf meanFamilyPgf h
  generalize hD : 1 - c * (r - 1) = D at hden ⊢
  field_simp [hden, pow_ne_zero 2 hden]
  rw [← hD]
  ring

theorem family_initial (r z : ℝ) : familyPgf 1 0 1 r z = z := by
  unfold familyPgf h
  ring

theorem family_mean {α : Type*} [Fintype α] (p z : α → ℝ)
    (hp : ∑ i, p i = 1) (β c d : ℝ)
    (hden : 1 - c * ((∑ i, p i * z i) - 1) ≠ 0) :
    (∑ i, p i * familyPgf β c d (∑ j, p j * z j) (z i)) =
      meanFamilyPgf β c (∑ j, p j * z j) := by
  unfold familyPgf meanFamilyPgf
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  calc
    (∑ i, p i * (1 + h β c * ((∑ j, p j * z j) - 1) +
        d * (z i - ∑ j, p j * z j))) =
      ∑ i, (p i * (1 + h β c * ((∑ j, p j * z j) - 1)) +
        d * (p i * z i) - p i * (d * ∑ j, p j * z j)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ i, p i) * (1 + h β c * ((∑ j, p j * z j) - 1)) +
        d * ((∑ i, p i * z i) - (∑ i, p i) * (∑ j, p j * z j)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
    _ = 1 + h β c * ((∑ j, p j * z j) - 1) := by rw [hp]; ring

end TkfComposition
