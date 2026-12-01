module
public import StarBias.Tables

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators Topology
open Filter Set
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem cat_law_probability (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    (∀ g : Fin 15, 0 ≤ catLaw X Y g) ∧ (∑ g : Fin 15, catLaw X Y g) = 1 := by
  have hXm : 0 ≤ 1-X := sub_nonneg.mpr hX1
  have hYm : 0 ≤ 1-Y := sub_nonneg.mpr hY1
  have hw1 : 0 ≤ Y-Y^3 := by
    have he : Y-Y^3 = Y*(1-Y)*(1+Y) := by ring
    rw [he]; positivity
  have hw2 : 0 ≤ 2-3*Y+Y^3 := by
    have he : 2-3*Y+Y^3 = (1-Y)^2*(Y+2) := by ring
    rw [he]; positivity
  constructor
  · intro g
    fin_cases g <;>
      simp +decide [catLaw,catMSC,finish3,finish4,topologyEvent,quartet,
        properClades,clades,leaves] <;> positivity
  · simp_rw [cat_law_formula]
    norm_num [catLawPolynomial,Fin.sum_univ_succ]
    ring

theorem bal_law_probability (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    (∀ g : Fin 15, 0 ≤ balLaw X Y g) ∧ (∑ g : Fin 15, balLaw X Y g) = 1 := by
  have hXm : 0 ≤ 1-X := sub_nonneg.mpr hX1
  have hYm : 0 ≤ 1-Y := sub_nonneg.mpr hY1
  constructor
  · intro g
    fin_cases g <;>
      simp +decide [balLaw,balMSC,finish3,finish4,topologyEvent,quartet,
        properClades,clades,leaves] <;> positivity
  · simp_rw [bal_law_formula]
    norm_num [balLawPolynomial,Fin.sum_univ_succ]
    ring

/-- The algebraic identities needed for the full dominance classification. -/
theorem caterpillar_identities (X Y : ℝ) :
    catSuccess 1 X Y / 3 + 2 * catSuccess 3 X Y / 3 - catSuccess 2 X Y = gainA X Y ∧
    catSuccess 5 X Y - catSuccess 3 X Y = gainB X Y ∧
    catSuccess 4 X Y = (catSuccess 3 X Y + catSuccess 5 X Y) / 2 := by
  constructor
  · simp_rw [cat_risk_formula]
    norm_num [catPolynomial,gainA] <;> ring
  constructor
  · simp_rw [cat_risk_formula]
    norm_num [catPolynomial,gainB] <;> ring
  · simp_rw [cat_risk_formula]
    norm_num [catPolynomial] <;> ring

theorem balanced_identities (X Y : ℝ) :
    balSuccess 3 X Y = balSuccess 5 X Y ∧
    balSuccess 4 X Y = balSuccess 5 X Y ∧
    balSuccess 1 X Y / 3 + 2 * balSuccess 5 X Y / 3 = balSuccess 2 X Y := by
  constructor
  · simp_rw [bal_risk_formula]
    norm_num [balPolynomial]
  constructor
  · simp_rw [bal_risk_formula]
    norm_num [balPolynomial]
  · simp_rw [bal_risk_formula]
    norm_num [balPolynomial] <;> ring

/-- Positive decompositions avoid relying on a numerical branch-length grid. -/
theorem gains_positive (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) : 0 < gainA X Y ∧ 0 < gainB X Y := by
  have hXm : 0 < 1-X := sub_pos.mpr hX1
  have hYm : 0 < 1-Y := sub_pos.mpr hY1
  have hmid : 0 < 2+2*Y-Y^2 := by
    have hprod := mul_nonneg hY0.le (sub_nonneg.mpr hY1.le)
    nlinarith
  have ha : Y^3-3*Y^2+3 = 1+(1-Y)*(2+2*Y-Y^2) := by ring
  have hb : 6-X*(Y^3+Y^2-Y+3) = 2+4*(1-X)+X*(1-Y)*(Y+1)^2 := by ring
  constructor
  · dsimp [gainA]
    rw [ha]
    positivity
  · dsimp [gainB]
    rw [hb]
    positivity

/-- Four boundary values used as limits, not as substitutes for positive-branch hypotheses. -/
theorem boundary_values (c : Fin 7) :
    catSuccess c 0 0 = (![1/3,1,1,1,1,1,1/3] : Fin 7 → ℝ) c ∧
    balSuccess c 0 0 = (![1,1,1,1,1,1,1/9] : Fin 7 → ℝ) c ∧
    catSuccess c 1 1 = (![1/18,11/162,31/486,5/81,5/81,5/81,29/486] : Fin 7 → ℝ) c ∧
    balSuccess c 1 1 = (![1/9,5/81,19/243,7/81,7/81,7/81,23/243] : Fin 7 → ℝ) c := by
  fin_cases c <;> norm_num [cat_risk_formula,bal_risk_formula,catPolynomial,balPolynomial]

/-- Continuity transfers a one-sided open-domain inequality to its endpoint. -/
theorem nonneg_at_zero (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ f t) : 0 ≤ f 0 := by
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact h t ht.1 ht.2

/-- Every risk function is polynomial in the two finite Kingman branch parameters. -/
theorem cat_continuous (c : Fin 7) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => catSuccess c (f t) (g t)) := by
  simp_rw [cat_risk_formula]
  fin_cases c <;> dsimp [catPolynomial] <;> fun_prop

theorem bal_continuous (c : Fin 7) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => balSuccess c (f t) (g t)) := by
  simp_rw [bal_risk_formula]
  fin_cases c <;> dsimp [balPolynomial] <;> fun_prop

theorem weightedCat_continuous (w : Fin 7 → ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => weightedCat w (f t) (g t)) := by
  unfold weightedCat
  exact continuous_finsetSum _ (fun c _ => continuous_const.mul (cat_continuous c f g hf hg))

theorem weightedBal_continuous (w : Fin 7 → ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => weightedBal w (f t) (g t)) := by
  unfold weightedBal
  exact continuous_finsetSum _ (fun c _ => continuous_const.mul (bal_continuous c f g hf hg))

end StarBias
