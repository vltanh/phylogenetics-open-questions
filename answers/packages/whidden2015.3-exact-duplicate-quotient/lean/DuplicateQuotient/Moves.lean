module
public import DuplicateQuotient.Defs
@[expose] public section
open scoped BigOperators
namespace DuplicateQuotient

theorem edge_mass_symmetry {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ)
    (hs : ∀ x y, edge x y = edge y x) (c d : C) :
    edgeMass colour edge c d = edgeMass colour edge d c := by
  classical
  unfold edgeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  exact hs _ _

/-- Count inverse raw moves before identifying colour-equivalent destinations. -/
theorem coloured_edge_reciprocity {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ) (k : C → C → ℝ)
    (hs : ∀ x y, edge x y = edge y x)
    (hk : ∀ x d, (∑ y : {y // colour y = d}, edge x y) = k (colour x) d)
    (c d : C) :
    (Fintype.card {x // colour x = c} : ℝ) * k c d =
      (Fintype.card {x // colour x = d} : ℝ) * k d c := by
  classical
  have heq : ∀ c d, edgeMass colour edge c d =
      (Fintype.card {x // colour x = c} : ℝ) * k c d := by
    intro c d
    unfold edgeMass
    have point (x : {x // colour x = c}) :
        (∑ y : {y // colour y = d}, edge x y) = k c d := by rw [hk, x.property]
    simp [point]
  rw [← heq, ← heq]
  exact edge_mass_symmetry colour edge hs c d

/-- Detailed balance written as accepted probability flow. -/
theorem mh_flow_balance (wx wy qxy qyx : ℝ) :
    min (wx * qxy) (wy * qyx) = min (wy * qyx) (wx * qxy) := by
  exact min_comm _ _

theorem mh_acceptance_flow (a b : ℝ) (ha : 0 < a) :
    a * min 1 (b / a) = min a b := by
  rw [mul_min_of_nonneg _ _ (le_of_lt ha), mul_one]
  rw [mul_div_cancel₀ _ (ne_of_gt ha)]

/-- For raw NNI followed by an independent chart draw, multiplicities cancel. -/
theorem raw_nni_ratio (mc md kcd kdc wc wd hc hd : ℝ)
    (hmc : mc ≠ 0) (hkcd : kcd ≠ 0) (hwc : wc ≠ 0) (hhd : hd ≠ 0)
    (balance : mc * kcd = md * kdc) :
    (md * wd * kdc * hc) / (mc * wc * kcd * hd) = (wd * hc) / (wc * hd) := by
  have hnum : md * wd * kdc * hc = (mc * kcd) * (wd * hc) := by
    rw [balance]
    ring
  rw [hnum]
  field_simp [hmc, hkcd, hwc, hhd] <;> ring

end DuplicateQuotient
