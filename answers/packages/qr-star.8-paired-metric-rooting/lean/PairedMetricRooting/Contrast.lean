module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

theorem contrast_by_sister (height : Heights) (offset : Fin 3 → ℝ)
    (delta H u v : ℝ) (hv : H ≤ v)
    (h : ∀ s, H ≤ s → offset 0 - offset 1 + height 0 s - height 1 s = delta) :
    contrast height offset v v = delta ∧
    contrast height offset u v =
      delta - ((height 0 v - height 0 u) + (height 2 v - height 2 u)) ∧
    contrast height offset v u =
      delta + ((height 1 v - height 1 u) + (height 2 v - height 2 u)) := by
  have eq := h v hv
  unfold contrast pathDistance
  refine ⟨?_,?_,?_⟩ <;> linarith only [eq]

theorem rate_preimage_width (integrated : ℝ → ℝ) (r0 a b u v : ℝ)
    (hr0 : 0 < r0) (huv : u ≤ v)
    (hslope : ∀ x y, x ≤ y → 2 * r0 * (y - x) ≤ integrated y - integrated x)
    (ha : a ≤ integrated u) (hb : integrated v ≤ b) :
    v - u ≤ (b - a) / (2 * r0) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * r0)]
  linarith only [hslope u v huv,ha,hb]

theorem paired_atom (mass residual : Set ℝ → ℝ) (p κ r0 η : ℝ)
    (hη : 0 ≤ η) (hres : ∀ a b, a ≤ b → 0 ≤ residual (Set.Icc a b))
    (hbound : IntervalBound residual (κ / (2 * r0)))
    (hmix : ∀ a b, a ≤ b →
      mass (Set.Icc a b) =
        (if a ≤ 0 ∧ 0 ≤ b then p ^ 2 else 0) + residual (Set.Icc a b)) :
    mass (Set.Icc 0 0) = p ^ 2 ∧
      mass (Set.Icc (-8 * η) (8 * η)) ≤ p ^ 2 + 8 * η * κ / r0 := by
  constructor
  · have zero : residual (Set.Icc 0 0) = 0 :=
      le_antisymm (by simpa using hbound 0 0 le_rfl) (hres 0 0 le_rfl)
    rw [hmix 0 0 le_rfl,zero]
    simp
  · have le : -8 * η ≤ 8 * η := by linarith
    rw [hmix _ _ le,ite_eq_left (show -8 * η ≤ 0 ∧ 0 ≤ 8 * η by constructor <;> linarith)]
    refine add_le_add_right ?_ _
    exact (hbound _ _ le).trans_eq (by ring)

theorem gap_and_two_locus (t : ℝ) :
    mscTrue t ^ 2 - mscWrong t ^ 2 = gap t ∧
      1 - mscTrue t ^ 2 ≤ (4 / 3) * Real.exp (-t) := by
  unfold mscTrue mscWrong gap
  constructor
  · ring
  · nlinarith [sq_nonneg (Real.exp (-t))]

end PairedMetricRooting
