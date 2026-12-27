module

public import SampledNetwork.Bayes
public import SampledNetwork.Experiment

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



namespace Proof

/-- Theorem `thm:galls`. A level-one temporal family realizes the rare-revelation lower bound. -/
theorem pendant_networks (g : ℕ) (hg : 0 < g) :
    ∃ (family : (Fin g → Bool) → Network (Fin (g-1) ⊕ Fin g × Fin 7) (Fin g × Fin 3))
      (choose : (Fin g → Bool) → (Fin (g-1) ⊕ Fin g × Fin 7) → (Fin (g-1) ⊕ Fin g × Fin 7)),
      (∀ r, (family r).binaryTreeChild ∧ (family r).levelAtMost 1 ∧
        (∃ τ, (family r).temporal τ) ∧
        (∀ v, (family r).retic v ↔ ∃ i, v = .inr (i,3)) ∧
        (∀ a, (family r).legalSwitch (choose a))) ∧
      (∀ a i, choose a (.inr (i,3)) = .inr (i,if a i then 1 else 2)) ∧
      (∀ r z, (family r).isomorphic (family z) → r = z) ∧
      ∀ (m : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1 / 2 →
        (∑ a : Flags m g, flagMass η a) = 1 ∧
        ∀ estimate : (Fin m → Finset (Finset (Fin g × Fin 3))) → Fin g → Bool,
          ∃ r, eventMass (flagMass η) (fun a : Flags m g =>
            estimate (fun i => (family r).projectedClusters (choose (a i)) univ) = r)
            ≤ (1 - (1 - η)^m / 2)^g := by
  refine ⟨Gall.net hg,Gall.sw,fun r => ⟨Gall.tree hg r,Gall.level hg r,
    ⟨_,Gall.temporal hg r⟩,Gall.hybrids hg r,Gall.legal hg r⟩,
    fun _ _ => rfl,Gall.distinct hg,?_⟩
  intro m η hη
  refine ⟨Bayes.flags_total _ _ _,?_⟩
  intro estimate
  obtain ⟨r,bound⟩ := unrevealed_bits_lower m g η hη
    (fun x => estimate (fun i => Gall.read hg (x i)))
  refine ⟨r,?_⟩
  have eq (a : Flags m g) (i : Fin m) :
      Gall.read hg (reveal r a i) =
        (Gall.net hg r).projectedClusters (Gall.sw (a i)) univ :=
    Gall.encode hg r (a i)
  simp only [eq] at bound
  exact bound

/-- Theorem `thm:log`. A necessary sample size for uniform success. -/
theorem sample_necessity (g m : ℕ) (hg : 0 < g) (η δ : ℝ)
    (hη : 0 < η ∧ η ≤ 1 / 2) (hδ : 0 < δ ∧ δ ≤ 1 / 4)
    (high : 1 - δ ≤ (1 - (1 - η)^m / 2)^g) :
    Real.log (3 * g / (8 * δ)) / (-Real.log (1-η)) ≤ m ∧
    Real.log (3 * g / (8 * δ)) / (2 * η) ≤
      Real.log (3 * g / (8 * δ)) / (-Real.log (1-η)) := by
  have g1 : 1 ≤ (g : ℝ) := by exact_mod_cast hg
  have gp : 0 < (g : ℝ) := by positivity
  have dp : 0 < 1-δ := by linarith [hδ.2]
  have d := hδ.1
  have a := hη.1
  have z : 0 < 1-η := by linarith [hη.2]
  have ln : 0 < -Real.log (1-η) := neg_pos.mpr (Real.log_neg z (by linarith))
  let p := (1-η)^m
  have pp : 0 < p := pow_pos z _
  have small : p ≤ 1 := pow_le_one₀ z.le (by linarith)
  have power : 1-δ ≤ Real.exp (-((g:ℝ)*p/2)) := by
    rw [show -((g:ℝ)*p/2) = (g:ℝ)*(-(p/2)) by ring,Real.exp_natCast_mul]
    exact high.trans (pow_le_pow_left₀ (show 0 ≤ 1-p/2 by linarith)
      (by linarith [Real.add_one_le_exp (-(p/2))]) _)
  rw [Real.exp_neg,le_inv_comm₀ dp (Real.exp_pos _)] at power
  have q := (Real.add_one_le_exp _).trans power
  rw [← one_div,le_div_iff₀ dp] at q
  have ratio : 3 * (g:ℝ) / (8*δ) ≤ p⁻¹ := by
    rw [← one_div,le_div_iff₀ pp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_pos gp pp).le (sub_nonneg.mpr hδ.2)]
  have big : 1 < 3 * (g:ℝ) / (8*δ) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [hδ.2]
  constructor
  · rw [div_le_iff₀ ln]
    have m1 := Real.log_le_log (lt_trans zero_lt_one big) ratio
    rw [Real.log_inv,Real.log_pow] at m1
    linarith
  apply div_le_div_of_nonneg_left (Real.log_pos big).le ln
  have x := Real.log_le_sub_one_of_pos (inv_pos.mpr z)
  rw [Real.log_inv] at x
  apply x.trans
  rw [← one_div,sub_le_iff_le_add,div_le_iff₀ z]
  nlinarith [mul_nonneg hη.1.le (sub_nonneg.mpr hη.2)]

end Proof

end

end SampledNetwork
