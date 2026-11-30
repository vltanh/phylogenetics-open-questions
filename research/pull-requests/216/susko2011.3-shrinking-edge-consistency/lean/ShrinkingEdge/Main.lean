import ShrinkingEdge.Model
import ShrinkingEdge.PhyloDefs
import ShrinkingEdge.Separation
import ShrinkingEdge.Limits
import ShrinkingEdge.Existence
import ShrinkingEdge.GeneralMain

namespace ShrinkingEdge
open scoped BigOperators
open Filter
noncomputable section

theorem wrong_quartet_separation (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (hδ : 0 < a*b*c*d*(1-y^2))
    (q : Pattern r → ℝ) (hw : wrongQuartet r q) :
    IsLaw q ∧ a*b*c*d*(1-y^2) ≤ (4 * (r : ℝ) / (r - 1)) *
      l1 (quartetLaw r a b y c d) q := by
  rcases hw with ⟨τ, hτ, a', b', y', c', d', hv, rfl⟩
  have hq := topologyLaw_isLaw r (by omega) τ a' b' y' c' d' hv
  refine ⟨hq, ?_⟩
  have hp := quartetLaw_isLaw r (by omega) a b y c d h
  have ht : τ = 1 ∨ τ = 2 := by fin_cases τ <;> simp_all
  rcases ht with rfl | rfl
  · have hh := gap2_lipschitz r hr _ _ hp hq
    rw [gap2_true r hr, gap2_wrong r hr, sub_zero, abs_of_pos hδ] at hh
    exact hh
  · have hh := gap3_lipschitz r hr _ _ hp hq
    rw [gap3_true r hr, gap3_wrong r hr, sub_zero, abs_of_pos hδ] at hh
    exact hh

theorem quartet_risk_bound (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (hδ : 0 < a*b*c*d*(1-y^2))
    (n : ℕ) (hn : 0 < n) :
    quartetRisk r a b y c d n ≤
      256 * ((r : ℝ) / (r - 1)) ^ 2 * ((r : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (a*b*c*d*(1-y^2)) ^ 2) := by
  have hp := quartetLaw_isLaw r (by omega) a b y c d h
  have hp0 := quartetLaw_pos r (by omega) a b y c d h ha hb hc hd
  have hL : 0 ≤ 4 * (r : ℝ) / (r - 1) := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    exact div_nonneg (by positivity) (by linarith)
  have hbnd := bad_fit_risk _ hp hp0 (wrongQuartet r)
    (a*b*c*d*(1-y^2)) (4 * (r : ℝ) / (r - 1)) hδ hL
    (wrong_quartet_separation r hr a b y c d h hδ) n hn
  have hcard : (Fintype.card (Pattern r) : ℝ) = (r : ℝ) ^ 4 := by
    simp only [Pattern, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  rw [hcard] at hbnd
  change probability _ _ _ ≤ _
  convert hbnd using 1 <;> ring

theorem wrong_maximum_implies_bad (r : ℕ) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (n : ℕ) (w : Sample (Pattern r) n)
    (f : QuartetFit) (hf : IsMLQuartet r (counts w) f) (ht : f.topology ≠ 0) :
    badFit (quartetLaw r a b y c d) (wrongQuartet r) w := by
  refine ⟨fittedLaw r f, ?_, ?_⟩
  · exact ⟨f.topology, ht, f.a, f.b, f.y, f.c, f.d, hf.1, rfl⟩
  · simpa [topologyLaw] using hf.2 0 a b y c d h

theorem ml_wrong_probability_le_risk (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (n : ℕ) (est : Sample (Pattern r) n → QuartetFit)
    (hest : ∀ w, IsMLQuartet r (counts w) (est w)) :
    probability (quartetLaw r a b y c d) n (fun w => (est w).topology ≠ 0) ≤
      quartetRisk r a b y c d n := by
  classical
  have hp := quartetLaw_isLaw r hr a b y c d h
  apply expect_mono _ hp.1
  intro w
  by_cases ht : (est w).topology ≠ 0
  · have hw := wrong_maximum_implies_bad r a b y c d h n w (est w) (hest w) ht
    simp only [if_pos ht, if_pos hw]
  · simp only [if_neg ht]
    split_ifs <;> norm_num

theorem ml_topology_risk_bound (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (hδ : 0 < a*b*c*d*(1-y^2))
    (n : ℕ) (hn : 0 < n) (est : Sample (Pattern r) n → QuartetFit)
    (hest : ∀ w, IsMLQuartet r (counts w) (est w)) :
    probability (quartetLaw r a b y c d) n (fun w => (est w).topology ≠ 0) ≤
      256 * ((r : ℝ) / (r - 1)) ^ 2 * ((r : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (a*b*c*d*(1-y^2)) ^ 2) := by
  exact le_trans (ml_wrong_probability_le_risk r (by omega) a b y c d h n est hest)
    (quartet_risk_bound r hr a b y c d h ha hb hc hd hδ n hn)

theorem shrinking_signal_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hδ : ∀ n, 0 < a n*b n*c n*d n*(1-y n^2))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) *
      (a n*b n*c n*d n*(1-y n^2)) ^ 2) atTop atTop) :
    Tendsto (fun n => quartetRisk r (a n) (b n) (y n) (c n) (d n) n) atTop (𝓝 0) := by
  have hL : 0 ≤ 4 * (r : ℝ) / (r - 1) := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    exact div_nonneg (by positivity) (by linarith)
  exact bad_fit_tends_zero
    (fun n => quartetLaw r (a n) (b n) (y n) (c n) (d n))
    (fun n => quartetLaw_isLaw r (by omega) _ _ _ _ _ (h n))
    (fun n => quartetLaw_pos r (by omega) _ _ _ _ _ (h n) (ha n) (hb n) (hc n) (hd n))
    (wrongQuartet r) (fun n => a n*b n*c n*d n*(1-y n^2))
    (4 * (r : ℝ) / (r - 1)) hL hδ
    (fun n => wrong_quartet_separation r hr _ _ _ _ _ (h n) (hδ n)) hscale

theorem root_n_edge_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hy : ∀ n, y n < 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1-y n)^2) atTop atTop) :
    Tendsto (fun n => quartetRisk r (a n) (b n) (y n) (c n) (d n) n) atTop (𝓝 0) := by
  have hgap : ∀ n, 0 < a n*b n*c n*d n*(1-y n^2) := by
    intro n
    have hp : 0 < a n*b n*c n*d n := lt_of_lt_of_le hA (hprod n)
    have hy0 := (h n).2.2.1.1
    have hym : 0 < 1 - y n ^ 2 := by
      have hh := mul_pos (sub_pos.mpr (hy n)) (show 0 < 1 + y n by linarith)
      nlinarith
    exact mul_pos hp hym
  exact shrinking_signal_consistency r hr a b y c d h ha hb hc hd hgap
    (signal_scale_dominates (fun n => a n*b n*c n*d n) y A hA hprod
      (fun n => (h n).2.2.1) hscale)

theorem ml_success_tends_one (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hy : ∀ n, y n < 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1-y n)^2) atTop atTop)
    (est : (n : ℕ) → Sample (Pattern r) n → QuartetFit)
    (hest : ∀ n w, IsMLQuartet r (counts w) (est n w)) :
    Tendsto (fun n => probability (quartetLaw r (a n) (b n) (y n) (c n) (d n)) n
      (fun w => (est n w).topology = 0)) atTop (𝓝 1) := by
  have hp := fun n => quartetLaw_isLaw r (by omega) (a n) (b n) (y n) (c n) (d n) (h n)
  have hbnd := root_n_edge_consistency r hr a b y c d h ha hb hc hd hy A hA hprod hscale
  have hbad : Tendsto (fun n => probability (quartetLaw r (a n) (b n) (y n) (c n) (d n)) n
      (fun w => (est n w).topology ≠ 0)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (probability_bounds _ (hp n) n _).1)
      (fun n => ml_wrong_probability_le_risk r (by omega) _ _ _ _ _ (h n) n (est n) (hest n)) hbnd
  have heq : ∀ n, probability (quartetLaw r (a n) (b n) (y n) (c n) (d n)) n
      (fun w => (est n w).topology = 0) =
      1 - probability (quartetLaw r (a n) (b n) (y n) (c n) (d n)) n
        (fun w => (est n w).topology ≠ 0) := by
    intro n
    simpa using probability_not _ (hp n) n (fun w => (est n w).topology ≠ 0)
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad

theorem shrinking_length_ml_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b t c d : ℕ → ℝ)
    (h : ∀ n, ValidEdges (a n) (b n) (Real.exp (-t n)) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (A : ℝ) (hA : 0 < A) (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop atTop)
    (est : (n : ℕ) → Sample (Pattern r) n → QuartetFit)
    (hest : ∀ n w, IsMLQuartet r (counts w) (est n w)) :
    Tendsto (fun n => probability
      (quartetLaw r (a n) (b n) (Real.exp (-t n)) (c n) (d n)) n
      (fun w => (est n w).topology = 0)) atTop (𝓝 1) := by
  have hsmall : ∀ᶠ n in atTop, t n ≤ 1 :=
    ht0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hy : ∀ n, Real.exp (-t n) < 1 := by
    intro n
    apply Real.exp_lt_one_iff.mpr
    linarith [ht n]
  exact ml_success_tends_one r hr a b (fun n => Real.exp (-t n)) c d h
    ha hb hc hd hy A hA hprod
    (length_scale_to_fidelity t (fun n => (ht n).le) hsmall hscale) est hest

end
end ShrinkingEdge
