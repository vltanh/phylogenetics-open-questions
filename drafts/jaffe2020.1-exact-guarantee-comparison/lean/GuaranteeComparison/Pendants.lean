import GuaranteeComparison.Main

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator

namespace GuaranteeComparison
namespace Branch

theorem scalePendants_down (c : ℝ) (t : Branch) (i : t.Leaves) :
    (t.scalePendants c).down (t.scaleLeavesEquiv c i) = c * t.down i := by
  induction t with
  | leaf w => rfl
  | fork w l r il ir =>
      rcases i with i | i
      · simpa [scalePendants, scaleLeavesEquiv, down, mul_assoc, mul_left_comm] using
          congrArg (fun x => w * x) (il i)
      · simpa [scalePendants, scaleLeavesEquiv, down, mul_assoc, mul_left_comm] using
          congrArg (fun x => w * x) (ir i)

theorem scalePendants_kernel (c : ℝ) (t : Branch) (i j : t.Leaves) :
    (t.scalePendants c).kernel (t.scaleLeavesEquiv c i) (t.scaleLeavesEquiv c j) =
      c ^ 2 * t.kernel i j := by
  induction t with
  | leaf w => simp [scalePendants, kernel]
  | fork w l r il ir =>
      rcases i with i | i <;> rcases j with j | j
      · exact il i j
      · change (l.scalePendants c).down (l.scaleLeavesEquiv c i) *
          (r.scalePendants c).down (r.scaleLeavesEquiv c j) = _
        rw [scalePendants_down, scalePendants_down]
        dsimp [kernel]
        ring
      · change (r.scalePendants c).down (r.scaleLeavesEquiv c i) *
          (l.scalePendants c).down (l.scaleLeavesEquiv c j) = _
        rw [scalePendants_down, scalePendants_down]
        dsimp [kernel]
        ring
      · exact ir i j

theorem scalePendants_interior (c δ η : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hη : η < 1) (hcap : c * η < 1) (t : Branch) :
    t.Valid δ η → (t.scalePendants c).Interior := by
  induction t with
  | leaf w =>
      intro ht
      exact ⟨mul_pos hc (hδ.trans_le ht.1),
        (mul_le_mul_of_nonneg_left ht.2 hc.le).trans_lt hcap⟩
  | fork w l r il ir =>
      rintro ⟨hwδ, hwη, hl, hr⟩
      exact ⟨hδ.trans_le hwδ, hwη.trans_lt hη, il hl, ir hr⟩

end Branch

namespace Tripod

theorem scalePendants_kernel (T : Tripod) (c : ℝ) (i j : T.Leaves) :
    (T.scalePendants c).kernel (T.scaleLeavesEquiv c i) (T.scaleLeavesEquiv c j) =
      c ^ 2 * T.kernel i j := by
  exact Branch.scalePendants_kernel c
    (.fork 1 T.first (.fork 1 T.second T.third)) i j

theorem scalePendants_interior (T : Tripod) (c δ η : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (hη : η < 1) (hcap : c * η < 1) (hT : T.Valid δ η) :
    (T.scalePendants c).Interior := by
  exact ⟨Branch.scalePendants_interior c δ η hc hδ hη hcap _ hT.1,
    Branch.scalePendants_interior c δ η hc hδ hη hcap _ hT.2.1,
    Branch.scalePendants_interior c δ η hc hδ hη hcap _ hT.2.2⟩

end Tripod

/-- Every nonnegative proportional error up to the upper corner is realized
by a genuine positive-edge tree of the same topology, through pendant scaling. -/
theorem proportional_error_realized (T : Tripod) (δ q t : ℝ)
    (hδ : 0 < δ) (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 ≤ t) (htu : t ≤ upperScale q) (hT : T.Valid δ (q ^ 2)) :
    ∃ c : ℝ, 0 < c ∧ (T.scalePendants c).Interior ∧
      ∀ i j, (T.scalePendants c).kernel (T.scaleLeavesEquiv c i) (T.scaleLeavesEquiv c j)
        - T.kernel i j = (t • T.kernel) i j := by
  let c := Real.sqrt (1 + t)
  have hctwo : c ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hq3 : q ^ 3 < 1 := by
    have h := mul_lt_mul_of_pos_right hq2 hq0
    nlinarith
  have htq : (1 + t) * q ≤ 1 := by
    have hscale : (1 + upperScale q) * q = 1 := by
      dsimp [upperScale]
      field_simp [hq0.ne']
      <;> ring
    nlinarith [mul_le_mul_of_nonneg_right htu hq0.le]
  have hsquare : (c * q ^ 2) ^ 2 ≤ q ^ 3 := by
    calc
      (c * q ^ 2) ^ 2 = ((1 + t) * q) * q ^ 3 := by rw [mul_pow, hctwo]; ring
      _ ≤ 1 * q ^ 3 := mul_le_mul_of_nonneg_right htq (pow_nonneg hq0.le 3)
      _ = _ := one_mul _
  have hcap : c * q ^ 2 < 1 := by nlinarith [sq_nonneg (c * q ^ 2 - 1)]
  refine ⟨c, hc, Tripod.scalePendants_interior T c δ (q ^ 2) hc hδ hq2 hcap hT, ?_⟩
  intro i j
  rw [Tripod.scalePendants_kernel, hctwo]
  change (1 + t) * T.kernel i j - T.kernel i j = t * T.kernel i j
  ring

end GuaranteeComparison
