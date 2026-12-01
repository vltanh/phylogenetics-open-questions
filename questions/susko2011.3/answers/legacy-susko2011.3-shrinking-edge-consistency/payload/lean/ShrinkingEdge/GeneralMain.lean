import ShrinkingEdge.GeneralSeparation
import ShrinkingEdge.Limits

namespace ShrinkingEdge
open scoped BigOperators
open Filter
noncomputable section

theorem wrong_gm_separation (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) (hδ : 0 < |determinantSignal r H A B C D|)
    (q : Pattern r → ℝ) (hw : wrongGM r q) :
    IsLaw q ∧ |determinantSignal r H A B C D| ≤
      (4 * r * (r.factorial : ℝ)^2) * l1 (gmLaw r H A B C D) q := by
  rcases hw with ⟨τ, hτ, H', A', B', C', D', hv, rfl⟩
  have hq := gmTopologyLaw_isLaw r τ H' A' B' C' D' hv
  refine ⟨hq, ?_⟩
  have hp := gmLaw_isLaw r H A B C D h
  have htrue := gm_true_gaps r H A B C D h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hwrong := gm_wrong_gaps r H' A' B' C' D'
    hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
  have ht : τ = 1 ∨ τ = 2 := by fin_cases τ <;> simp_all
  rcases ht with rfl | rfl
  · have hh := (determinant_gap_lipschitz r _ _ hp hq).1
    rw [htrue.1, hwrong.1, sub_zero] at hh
    exact hh
  · have hh := (determinant_gap_lipschitz r _ _ hp hq).2
    rw [htrue.2, hwrong.2, sub_zero] at hh
    exact hh

theorem general_markov_quartet_risk (r : ℕ) (H A B C D : StateMatrix r)
    (h : ValidGM r H A B C D) (hp0 : ∀ x, 0 < gmLaw r H A B C D x)
    (hδ : 0 < |determinantSignal r H A B C D|) (n : ℕ) (hn : 0 < n) :
    gmRisk r H A B C D n ≤
      256 * (r : ℝ)^2 * (r.factorial : ℝ)^4 * ((r : ℝ)^4 - 1) /
        ((n : ℝ) * determinantSignal r H A B C D ^ 2) := by
  have hb := bad_fit_risk _ (gmLaw_isLaw r H A B C D h) hp0 (wrongGM r)
    (|determinantSignal r H A B C D|) (4 * r * (r.factorial : ℝ)^2) hδ
    (by positivity) (wrong_gm_separation r H A B C D h hδ) n hn
  have hcard : (Fintype.card (Pattern r) : ℝ) = (r : ℝ)^4 := by
    simp only [Pattern, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  rw [hcard, sq_abs] at hb
  change probability _ _ _ ≤ _
  convert hb using 1 <;> ring

theorem general_markov_signal_consistency (r : ℕ)
    (H A B C D : ℕ → StateMatrix r)
    (h : ∀ n, ValidGM r (H n) (A n) (B n) (C n) (D n))
    (hp0 : ∀ n x, 0 < gmLaw r (H n) (A n) (B n) (C n) (D n) x)
    (hδ : ∀ n, 0 < |determinantSignal r (H n) (A n) (B n) (C n) (D n)|)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) *
      determinantSignal r (H n) (A n) (B n) (C n) (D n) ^ 2) atTop atTop) :
    Tendsto (fun n => gmRisk r (H n) (A n) (B n) (C n) (D n) n) atTop (𝓝 0) := by
  exact bad_fit_tends_zero
    (fun n => gmLaw r (H n) (A n) (B n) (C n) (D n))
    (fun n => gmLaw_isLaw r _ _ _ _ _ (h n)) hp0 (wrongGM r)
    (fun n => |determinantSignal r (H n) (A n) (B n) (C n) (D n)|)
    (4 * r * (r.factorial : ℝ)^2) (by positivity) hδ
    (fun n => wrong_gm_separation r _ _ _ _ _ (h n) (hδ n)) (by simpa only [sq_abs] using hscale)

theorem stationary_shrinking_gm_consistency (r : ℕ) (π : Fin r → ℝ)
    (Y A B C D : ℕ → StateMatrix r) (t : ℕ → ℝ)
    (h : ∀ n, ValidGM r (Matrix.diagonal π * Y n) (A n) (B n) (C n) (D n))
    (hp0 : ∀ n x, 0 < gmLaw r (Matrix.diagonal π * Y n) (A n) (B n) (C n) (D n) x)
    (hY : ∀ n, IsKernel r (Y n))
    (hstationary : ∀ n v, (∑ u, π u * Y n u v) = π v)
    (hdet : ∀ n, (Y n).det = Real.exp (-t n))
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a)
    (hprod : ∀ n, a ≤ (∏ u, π u)^2 * (A n).det * (B n).det * (C n).det * (D n).det)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n^2) atTop atTop) :
    Tendsto (fun n => gmRisk r (Matrix.diagonal π * Y n)
      (A n) (B n) (C n) (D n) n) atTop (𝓝 0) := by
  let prefactor : ℕ → ℝ := fun n =>
    (∏ u, π u)^2 * (A n).det * (B n).det * (C n).det * (D n).det
  have hid (n : ℕ) : determinantSignal r (Matrix.diagonal π * Y n)
      (A n) (B n) (C n) (D n) = prefactor n * (1 - (Real.exp (-t n))^2) := by
    rw [stationary_determinant_signal r π (Y n) (A n) (B n) (C n) (D n)
      (hY n) (hstationary n), hdet n]
    rfl
  have hy : ∀ n, Real.exp (-t n) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [ht n])⟩
  have hgap : ∀ n, 0 < determinantSignal r (Matrix.diagonal π * Y n)
      (A n) (B n) (C n) (D n) := by
    intro n
    rw [hid]
    have hp : 0 < prefactor n := lt_of_lt_of_le ha (hprod n)
    have he : Real.exp (-t n) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht n])
    have hh := mul_pos (sub_pos.mpr he) (show 0 < 1 + Real.exp (-t n) by positivity)
    exact mul_pos hp (by nlinarith)
  have hsmall : ∀ᶠ n in atTop, t n ≤ 1 :=
    ht0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hs := signal_scale_dominates prefactor (fun n => Real.exp (-t n)) a ha hprod hy
    (length_scale_to_fidelity t (fun n => (ht n).le) hsmall hscale)
  apply general_markov_signal_consistency r _ A B C D h hp0
    (fun n => abs_pos.mpr (ne_of_gt (hgap n)))
  simpa only [hid] using hs

theorem quartetMarginal_isLaw {Ω : Type*} [Fintype Ω]
    (r : ℕ) (project : Ω → Pattern r) (p : Ω → ℝ) (hp : IsLaw p) :
    IsLaw (quartetMarginal r project p) := by
  classical
  constructor
  · intro x
    apply Finset.sum_nonneg
    intro z _
    split_ifs
    · exact hp.1 z
    · exact le_rfl
  · unfold quartetMarginal
    rw [Finset.sum_comm]
    simpa using hp.2

theorem quartetMarginal_l1 {Ω : Type*} [Fintype Ω]
    (r : ℕ) (project : Ω → Pattern r) (p q : Ω → ℝ) :
    l1 (quartetMarginal r project p) (quartetMarginal r project q) ≤ l1 p q := by
  classical
  calc
    _ ≤ ∑ x : Pattern r, ∑ z : Ω, if project z = x then |p z - q z| else 0 := by
      apply Finset.sum_le_sum
      intro x _
      unfold quartetMarginal
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ z, |(if project z = x then p z else 0) -
            (if project z = x then q z else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro z _
          split_ifs <;> simp
    _ = l1 p q := by rw [Finset.sum_comm]; simp [l1]

/-- A wrong full-data fit need only have one discordant quartet witness.
The witness may depend on the fitted law. No union over quartets is required. -/
theorem quartet_witness_risk {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (r : ℕ) (p : Ω → ℝ) (hp : IsLaw p) (hp0 : ∀ z, 0 < p z)
    (wrong : (Ω → ℝ) → Prop) (δ : ℝ) (hδ : 0 < δ)
    (hwitness : ∀ q, wrong q → IsLaw q ∧
      ∃ (project : Ω → Pattern r) (H A B C D : StateMatrix r),
        ValidGM r H A B C D ∧ quartetMarginal r project p = gmLaw r H A B C D ∧
        δ ≤ |determinantSignal r H A B C D| ∧ wrongGM r (quartetMarginal r project q))
    (n : ℕ) (hn : 0 < n) :
    probability p n (badFit p wrong) ≤
      256 * (r : ℝ)^2 * (r.factorial : ℝ)^4 * ((Fintype.card Ω : ℝ) - 1) /
        ((n : ℝ) * δ^2) := by
  have hsep (q : Ω → ℝ) (hq : wrong q) :
      IsLaw q ∧ δ ≤ (4 * r * (r.factorial : ℝ)^2) * l1 p q := by
    rcases hwitness q hq with ⟨hqLaw, project, H, A, B, C, D, hv, heq, hs, hw⟩
    refine ⟨hqLaw, ?_⟩
    have hsig := lt_of_lt_of_le hδ hs
    have hh := (wrong_gm_separation r H A B C D hv hsig _ hw).2
    rw [← heq] at hh
    exact le_trans hs (le_trans hh (mul_le_mul_of_nonneg_left
      (quartetMarginal_l1 r project p q) (by positivity)))
  have hb := bad_fit_risk p hp hp0 wrong δ (4 * r * (r.factorial : ℝ)^2)
    hδ (by positivity) hsep n hn
  convert hb using 1 <;> ring

theorem quartet_witness_consistency {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (r : ℕ) (p : ℕ → Ω → ℝ) (hp : ∀ n, IsLaw (p n))
    (hp0 : ∀ n z, 0 < p n z) (wrong : (Ω → ℝ) → Prop)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hwitness : ∀ n q, wrong q → IsLaw q ∧
      ∃ (project : Ω → Pattern r) (H A B C D : StateMatrix r),
        ValidGM r H A B C D ∧ quartetMarginal r project (p n) = gmLaw r H A B C D ∧
        δ n ≤ |determinantSignal r H A B C D| ∧ wrongGM r (quartetMarginal r project q))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * δ n^2) atTop atTop) :
    Tendsto (fun n => probability (p n) n (badFit (p n) wrong)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (probability_bounds (p n) (hp n) n (badFit (p n) wrong)).1) ?_
    ((tendsto_const_nhds (x := 256 * (r : ℝ)^2 * (r.factorial : ℝ)^4 *
      ((Fintype.card Ω : ℝ) - 1))).div_atTop hscale)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact quartet_witness_risk r (p n) (hp n) (hp0 n) wrong (δ n) (hδ n)
    (hwitness n) n hn

theorem chosen_wrong_probability_le_badFit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (hp : IsLaw p) (wrong : (Ω → ℝ) → Prop) (n : ℕ)
    (fit : Sample Ω n → Ω → ℝ)
    (hfit : ∀ w, likelihood (counts w) p ≤ likelihood (counts w) (fit w)) :
    probability p n (fun w => wrong (fit w)) ≤ probability p n (badFit p wrong) := by
  classical
  apply expect_mono p hp.1
  intro w
  by_cases hw : wrong (fit w)
  · have hb : badFit p wrong w := ⟨fit w, hw, hfit w⟩
    simp only [if_pos hw, if_pos hb]
  · simp only [if_neg hw]
    split_ifs <;> norm_num

end
end ShrinkingEdge
