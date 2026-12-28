module

public import ExactCycleTest.Calibration
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem strict_cover (a : ℝ) (m : ℕ) (b : ℕ → ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : ∀ x ∈ Set.Icc a 1, 0 < bernstein m b x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ →
      ∀ k, k ≤ m → 0 ≤ restrict m b l r k := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ha')
    (bernstein_continuous m b).continuousOn
  obtain ⟨j,_,hj⟩ := (Finset.range (m+1)).exists_max_image (fun i => |b i|)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  let K := |b j| + 1
  have hK : 0 < K := by unfold K; positivity
  let c (i : ℕ) := 1/2*1 + (-(2*K)⁻¹)*b i
  have hc (i : ℕ) (hi : i ≤ m) : 0 ≤ c i ∧ c i ≤ 1 := by
    have hi' : |b i| ≤ |b j| := hj _ (Finset.mem_range.mpr (by omega : i < m+1))
    have hiK : |b i| ≤ K := by unfold K; linarith
    unfold c
    constructor <;> field_simp <;> linarith [(abs_le.mp hiK).1, (abs_le.mp hiK).2]
  have hx' := hb x hx
  let δ := bernstein m b x / (2*K*((m:ℝ)+1))
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro l r hl hlr hr hd k hk
  have hw := restrict_width m k c l r hk (ha.trans hl) hlr hr hc
  have hR : restrict m (fun _ => 1) l r k = 1 := by
    simp only [restrict_nested, bernstein_const]
  unfold c at hw
  rw [restrict_affine m k (fun _ => 1) b, hR,
    bernstein_affine m (fun _ => 1) b, bernstein_const] at hw
  have hz : 2*K*((m:ℝ)+1)*(r-l) ≤ bernstein m b x := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hd
  field_simp at hw
  have hz' : bernstein m b x ≤ bernstein m b l := hm ⟨hl, hlr.trans hr⟩
  linarith [mul_nonneg hK.le (sub_nonneg.mpr hlr)]

end ExactCycleTest
