module
public import GMIQuartet.Model

public section

namespace GMIQuartet

open scoped BigOperators Matrix

theorem cyclic_centralizer {k : ℕ} {K : Type*} [CommRing K]
    (B : Square k K) (v : Fin k → K)
    (hV : IsUnit (Matrix.det (fun r i : Fin k => (B ^ i.val).mulVec v r)))
    (Z : Square k K) :
    Z * B = B * Z ↔ ∃! c : Fin k → K, Z = ∑ i : Fin k, c i • B ^ i.val := by
  let V : Square k K := fun r i => (B ^ i.val).mulVec v r
  let P (c : Fin k → K) : Square k K := ∑ i : Fin k, c i • B ^ i.val
  have eval (c : Fin k → K) : (P c).mulVec v = V.mulVec c := by
    dsimp only [P]
    rw [Matrix.sum_mulVec]
    ext r
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ i, c i * (B ^ i.val).mulVec v r) = ∑ i, (B ^ i.val).mulVec v r * c i
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have polynomialCommutes (c : Fin k → K) : Commute (P c) B := by
    apply Commute.sum_left
    intro i _
    exact ((Commute.self_pow B i.val).symm).smul_left (c i)
  change Z * B = B * Z ↔ ∃! c : Fin k → K, Z = P c
  constructor
  · intro h
    let c := V⁻¹.mulVec (Z.mulVec v)
    have hc : V.mulVec c = Z.mulVec v := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]
    have same : Z.mulVec v = (P c).mulVec v := by rw [eval, hc]
    have onBasis : Z * V = P c * V := by
      ext r i
      have hz : Commute Z B := h
      calc
        (Z * V) r i = (Z * B ^ i.val).mulVec v r := by
          rw [← Matrix.mulVec_mulVec]; rfl
        _ = (B ^ i.val).mulVec (Z.mulVec v) r := by
          rw [Matrix.mulVec_mulVec, (hz.pow_right i.val).eq]
        _ = (P c * V) r i := by
          rw [same, Matrix.mulVec_mulVec, ← ((polynomialCommutes c).pow_right i.val).eq,
            ← Matrix.mulVec_mulVec]
          rfl
    have representation : Z = P c := by
      have := congrArg (fun M : Square k K => M * V⁻¹) onBasis
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one] using this
    refine ⟨c, representation, fun b hb => ?_⟩
    have hbc : V.mulVec b = V.mulVec c := by rw [← eval, ← hb, hc]
    have := congrArg V⁻¹.mulVec hbc
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec] using this
  · rintro ⟨c, rfl, _⟩
    exact (polynomialCommutes c).eq

theorem normalized_rank_completion {k : ℕ} {K : Type*} [CommRing K]
    (q : Matrix (Pair k) (Pair k) K) (r c : Pair k)
    (hd : IsUnit (pivot q).det) (h : edgeEquation q r c = 0) :
    q r c = ∑ i : Fin k, ∑ j : Fin k, q r (pivotPair i) * (pivot q)⁻¹ i j * q (pivotPair j) c := by
  have he := sub_eq_zero.mp h
  rw [Matrix.nonsing_inv_apply _ hd]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hs : ∑ i : Fin k, ∑ j : Fin k,
      q r (pivotPair i) * (↑hd.unit⁻¹ * (pivot q).adjugate i j) * q (pivotPair j) c =
      ↑hd.unit⁻¹ * ∑ i : Fin k, ∑ j : Fin k,
      q r (pivotPair i) * (pivot q).adjugate i j * q (pivotPair j) c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs, ← he, ← mul_assoc]
  have hu : ↑hd.unit⁻¹ * (pivot q).det = 1 := Units.inv_mul hd.unit
  rw [hu, one_mul]

theorem cherry_factor_commutation {k : ℕ} {K : Type*} [CommRing K] [NeZero k]
    (A B : Square k K) (d : Fin k → Fin k → K) (j : Fin k) :
    commEquation (fun i => A * Matrix.diagonal (d i) * B) j = 0 := by
  let D (i : Fin k) : Square k K := Matrix.diagonal (d i)
  have key (i j : Fin k) :
      (A * D i * B) * (A * D 0 * B).adjugate * (A * D j * B) =
        (B.det * A.det) • (A * (D i * (D 0).adjugate * D j) * B) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc
      _ = A * D i * (B * B.adjugate) * (D 0).adjugate *
          (A.adjugate * A) * D j * B := by simp only [mul_assoc]
      _ = _ := by
        rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, mul_assoc]
        rw [mul_comm A.det B.det]
  have swap : D 1 * (D 0).adjugate * D j = D j * (D 0).adjugate * D 1 := by
    simp only [D, Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun _ => by ring
  change (A * D 1 * B) * (A * D 0 * B).adjugate * (A * D j * B) -
    (A * D j * B) * (A * D 0 * B).adjugate * (A * D 1 * B) = 0
  rw [key 1 j, key j 1, swap, sub_self]

end GMIQuartet
