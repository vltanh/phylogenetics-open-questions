module

public import TailTier.Defs

public section

open scoped BigOperators

namespace TailTier

/-- Lemma 1. The \(d\) parallel-pair eliminations use at most one
    additional transfer for a pair next to the planted root. -/
theorem repair_bound (pairs eliminations overhead : ℕ) (he : eliminations ≤ pairs)
    (ho : overhead ≤ 1) :
    eliminations + overhead ≤ repairBound pairs := by
  unfold repairBound
  omega

/-- Theorem 2. Compose two repairs and the simple rooted transfer path. -/
theorem projected_upper_bound (taxa retics repairA repairB simple : ℕ)
    (ha : repairA ≤ repairBound retics) (hb : repairB ≤ repairBound retics)
    (hs : simple ≤ rootedTailBound taxa retics) :
    repairA + simple + repairB ≤ projectedUpperBound taxa retics := by
  unfold projectedUpperBound
  omega

/-- Section 3. Eight rooted arc edits and two projections with four each. -/
theorem projected_edit_budget (rooted projectionA projectionB : ℕ)
    (hr : rooted ≤ 8) (ha : projectionA ≤ 4) (hb : projectionB ≤ 4) :
    rooted + projectionA + projectionB ≤ 16 := by
  omega

/-- Section 3. Telescoping the per-transfer defect bound. -/
theorem defect_distance_bound (defect : ℕ → ℤ) (length : ℕ) (delta : ℤ)
    (h : boundedChanges defect length delta) :
    |defect length - defect 0| ≤ (length : ℤ) * delta := by
  induction length with
  | zero => simp
  | succ length ih =>
    have hs := h length (Nat.lt_succ_self length)
    have hp := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    calc
      |defect (length + 1) - defect 0| =
          |(defect (length + 1) - defect length) + (defect length - defect 0)| := by
        congr 1
        ring
      _ ≤ |defect (length + 1) - defect length| + |defect length - defect 0| :=
        abs_add_le _ _
      _ ≤ delta + (length : ℤ) * delta := add_le_add hs hp
      _ = ((length + 1 : ℕ) : ℤ) * delta := by push_cast; ring

/-- Section 3. Counting rooted locations and ordered arc choices. -/
theorem projected_neighbor_bound (edges locations donors recipients : ℕ)
    (hl : locations ≤ edges) (hd : donors ≤ edges) (hr : recipients ≤ edges) :
    locations * donors * recipients ≤ edges^3 := by
  simpa only [pow_succ, pow_zero, one_mul] using
    Nat.mul_le_mul (Nat.mul_le_mul hl hd) hr

/-- Section 3. A bounded-degree transfer graph has at most exponentially
    many states within any specified radius. -/
theorem ball_growth_bound {G : Type*} [DecidableEq G]
    (neighbors : G → Finset G) (start : G) (degree radius : ℕ)
    (h : ∀ v, (neighbors v).card ≤ degree) :
    (ball neighbors start radius).card ≤ (degree + 1)^radius := by
  induction radius with
  | zero => simp [ball]
  | succ radius ih =>
    calc
      (ball neighbors start (radius + 1)).card ≤
          ∑ v ∈ ball neighbors start radius, (insert v (neighbors v)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ ball neighbors start radius, (degree + 1) := by
        apply Finset.sum_le_sum
        intro v _
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (h v))
      _ = (ball neighbors start radius).card * (degree + 1) := by
        simp [Finset.sum_const]
      _ ≤ (degree + 1)^radius * (degree + 1) := Nat.mul_le_mul_right _ ih
      _ = (degree + 1)^(radius + 1) := by rw [pow_succ]

end TailTier
