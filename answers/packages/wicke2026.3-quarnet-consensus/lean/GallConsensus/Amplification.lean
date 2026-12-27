module

public import GallConsensus.Defs

@[expose] public section

namespace GallConsensus
open Finset

theorem loss_le_one {α : Type*} [DecidableEq α] (a b : α) : loss a b ≤ 1 := by
  unfold loss
  split_ifs <;> omega

theorem subsets_card (m k : ℕ) : (subsets m k).card = m.choose k := by
  simp [subsets]

theorem hybridResidual_le {m : ℕ} (g : Gall m) (r : Ranking m) :
    hybridResidual g r ≤ m.choose 3 := by
  rw [← subsets_card m 3]
  unfold hybridResidual
  simpa using sum_le_sum (fun q (_ : q ∈ subsets m 3) => loss_le_one _ _)

theorem anchorResidual_le {m : ℕ} (g : Gall m) (r : Ranking m) :
    anchorResidual g r ≤ m.choose 3 := by
  rw [← subsets_card m 3]
  unfold anchorResidual
  simpa using sum_le_sum (fun q (_ : q ∈ subsets m 3) => loss_le_one _ _)

theorem ordinaryResidual_le {m : ℕ} (g : Gall m) (r : Ranking m) :
    ordinaryResidual g r ≤ m.choose 4 := by
  rw [← subsets_card m 4]
  unfold ordinaryResidual
  simpa using sum_le_sum (fun q (_ : q ∈ subsets m 4) => loss_le_one _ _)

theorem fullScore_expansion {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    fullScore K g profile = K * K * anchorScore g profile + remainder K g profile := by
  induction profile with
  | nil => simp [fullScore, anchorScore, remainder]
  | cons r rs ih =>
      simp only [fullScore, anchorScore, remainder, List.map_cons, List.sum_cons] at *
      rw [ih]
      unfold fullDistance
      ring

theorem remainder_le {m : ℕ} (K : ℕ) (g : Gall m) (profile : List (Ranking m)) :
    remainder K g profile ≤ residualCap m profile.length K := by
  induction profile with
  | nil => simp [remainder, residualCap]
  | cons r rs ih =>
      have a := Nat.mul_le_mul_left K (hybridResidual_le g r)
      have b := Nat.mul_le_mul_left K (anchorResidual_le g r)
      have c := ordinaryResidual_le g r
      simp only [remainder, List.map_cons, List.sum_cons, List.length_cons] at *
      unfold residualCap at *
      nlinarith

theorem scale_gap (a b : ℕ) : a * (a + b + 1) + b < (a + b + 1) ^ 2 := by
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (b * b)]

theorem cloneSize_pos (m M : ℕ) : 0 < cloneSize m M := by
  unfold cloneSize
  omega

theorem residualCap_lt_square (m M : ℕ) :
    residualCap m M (cloneSize m M) < cloneSize m M * cloneSize m M := by
  have h := scale_gap (2 * M * m.choose 3) (M * m.choose 4)
  unfold residualCap cloneSize
  nlinarith [h]

/-- The integer threshold separates Kemeny scores. -/
theorem amplified_threshold_iff (K A E R B : ℕ) (hE : E ≤ R) (hR : R < K * K) :
    K * K * A + E ≤ K * K * B + R ↔ A ≤ B := by
  constructor
  · intro h
    by_contra bad
    have hA : B + 1 ≤ A := by omega
    have hmul := Nat.mul_le_mul_left (K * K) hA
    nlinarith
  · intro h
    have hmul := Nat.mul_le_mul_left (K * K) h
    omega

theorem fullScore_threshold_iff {m : ℕ} (g : Gall m) (profile : List (Ranking m)) (B : ℕ) :
    fullScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length) ↔
      anchorScore g profile ≤ B := by
  rw [fullScore_expansion]
  exact amplified_threshold_iff _ _ _ _ _ (remainder_le _ _ _) (residualCap_lt_square _ _)

end GallConsensus
