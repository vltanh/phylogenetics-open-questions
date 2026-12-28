import CherryBounds.Orbits

namespace CherryBounds
noncomputable section
open Finset

private theorem univ_binary : (univ : Finset (ZMod 2)) = {0,1} := by decide

private theorem binary_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private theorem binary_two_eq_zero : (2 : ZMod 2) = 0 := by decide

theorem binary_total (a b : ℕ) : countTotal (binaryCounts a b) = a+b := by
  simp [countTotal, binaryCounts, univ_binary]

theorem binary_zero_correction (a b : ℕ) :
    correction (binaryCounts a b) (translate (0:ZMod 2)) =
      (1/2:ℝ)^(a+b) * binaryB a b := by
  by_cases hn : a+b=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    simp [ha,hb,correction,likelihood,binaryCounts,binaryB,univ_binary,binary_one_ne_zero]
  have hN : (a:ℝ)+b ≠ 0 := by exact_mod_cast hn
  have h0 : symEmpirical (binaryCounts a b) (translate (0:ZMod 2)) 0 =
      (a:ℝ)/((a:ℝ)+b) := by
    simp only [symEmpirical, binary_total, if_neg hn]
    simp [symCount, binaryCounts, translate, binary_one_ne_zero]
    field_simp [hN]
    <;> ring
  have h1 : symEmpirical (binaryCounts a b) (translate (0:ZMod 2)) 1 =
      (b:ℝ)/((a:ℝ)+b) := by
    simp only [symEmpirical, binary_total, if_neg hn]
    simp [symCount, binaryCounts, translate, binary_one_ne_zero]
    field_simp [hN]
    <;> ring
  have hprod : correction (binaryCounts a b) (translate (0:ZMod 2)) =
      ((a:ℝ)/((a:ℝ)+b))^a * ((b:ℝ)/((a:ℝ)+b))^b := by
    simpa [correction,likelihood,univ_binary,binaryCounts,binary_one_ne_zero] using
      congrArg₂ (fun x y : ℝ => x^a*y^b) h0 h1
  rw [hprod]
  have ha : (a:ℝ)/((a:ℝ)+b) = (1/2)*(2*(a:ℝ)/((a:ℝ)+b)) := by ring
  have hb : (b:ℝ)/((a:ℝ)+b) = (1/2)*(2*(b:ℝ)/((a:ℝ)+b)) := by ring
  rw [ha,hb,mul_pow,mul_pow,pow_add]
  unfold binaryB
  ring

theorem binary_nonzero_correction (a b : ℕ) :
    correction (binaryCounts a b) (translate (1:ZMod 2)) = (1/2:ℝ)^(a+b) := by
  have hq : ∀ g : ZMod 2,
      symEmpirical (binaryCounts a b) (translate (1:ZMod 2)) g = 1/2 := by
    intro g
    by_cases hn : a+b=0
    · simp [symEmpirical, binary_total, hn]
    · have hN : (a:ℝ)+b ≠ 0 := by exact_mod_cast hn
      have hc : g = 0 ∨ g = 1 := by decide +revert
      rcases hc with rfl | rfl <;>
        simp only [symEmpirical, binary_total, if_neg hn] <;>
        norm_num [symCount, binaryCounts, translate, binary_one_ne_zero, binary_two_eq_zero] <;>
        field_simp [hN] <;> ring_nf <;> simp [binary_two_eq_zero]
  simp only [correction, likelihood, hq]
  rw [prod_pow_eq_pow_sum]
  rw [show (∑ g, binaryCounts a b g) = a+b from binary_total a b]

end
end CherryBounds
