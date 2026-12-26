module
public import Parsimony.Score
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

def mgf (v : EdgeView) (z : ℝ) := E (site v) (fun d => z^d)

theorem product_mgf (v : EdgeView) (m : ℕ) {z : ℝ} (hz : 0 < z) :
    E (alignment v m) (fun d => z^d) = (mgf v z)^m := by
  induction m with
  | zero => simp [alignment,E]
  | succ m ih =>
    have eq (s : ℤ) : E ((site v).map fun y => (s+y.1,y.2)) (fun d => z^d) =
        mgf v z * z^s := by
      rw [E_map _ (fun d => s+d)]
      simp only [zpow_add₀ hz.ne',E_mul,mgf]
      ring
    rw [alignment,E_bind]
    simp only [eq,E_mul,ih,pow_succ]
    ring

theorem tail {v : EdgeView} (h : bounded v 0 (1/2)) {z b : ℝ} (hz : 0 < z)
    (hz' : z ≤ 1) (hb : mgf v z ≤ 1-b) (m : ℕ) :
    bad v m ≤ Real.exp (-(m : ℝ)*b) := by
  have h₀ : 0 ≤ mgf v z := pos_site h _ fun d => by positivity
  rw [bad,mass_eq,show -(m : ℝ)*b = (m : ℝ)*(-b) by ring,Real.exp_natCast_mul]
  refine le_trans ((pos_alignment h m).mono (g := fun d => z^d) ?_) ?_
  · intro d
    simp only [decide_eq_true_eq]
    split
    · exact one_le_zpow_of_nonpos₀ hz hz' (by assumption)
    · positivity
  · rw [product_mgf v m hz]
    exact pow_le_pow_left₀ h₀ (by linarith [Real.add_one_le_exp (-b)]) m

theorem mean_tail {v : EdgeView} (h : bounded v 0 (1/2)) {μ : ℝ}
    (hμ : 0 < μ) (hμ' : μ < 1) (hm : μ ≤ meanGap v) (m : ℕ) :
    bad v m ≤ Real.exp (-(m : ℝ)*(μ^2/2)) := by
  have hz : 0 < 1-μ := by linarith
  rw [mean_eq] at hm
  have hl : losses v ≤ (1-μ)/2 := by linarith [(sign_probs h).2.2]
  apply tail h hz (by linarith)
  rw [mgf,E_site,zpow_zero,zpow_one,zpow_neg_one]
  have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ μ^2/(1-μ) by positivity)
  have hi := mul_le_mul_of_nonneg_left hm hμ.le
  have eq : (μ^2/(1-μ))*((1-μ)/2) = μ^2/2 := by field_simp
  rw [eq] at hh
  have id : (1-μ)⁻¹ - 1 = μ+μ^2/(1-μ) := by field_simp; ring
  rw [id]
  linarith

end Parsimony
