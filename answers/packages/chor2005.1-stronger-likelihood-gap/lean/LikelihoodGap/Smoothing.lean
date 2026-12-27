import LikelihoodGap.Defs

noncomputable section
open scoped BigOperators
namespace LikelihoodGap

theorem edgeFactor_nonneg (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (b : Bool) :
    0 ≤ edgeFactor p b := by
  cases b <;> simp only [edgeFactor, Bool.false_eq_true, if_false, if_true] <;> linarith

-- BEGIN TARGET smooth_interval
theorem smooth_interval (η p : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1 / 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    η ≤ smooth η p ∧ smooth η p ≤ 1 / 2 - η := by
  have hc : 0 ≤ 1 - 4 * η := by linarith
  have hlo := mul_nonneg hc hp
  have hhi := mul_nonneg hc (show 0 ≤ 1 / 2 - p by linarith)
  unfold smooth
  constructor <;> nlinarith
-- END TARGET smooth_interval

theorem edgeFactor_smooth (η p : ℝ) (hη : 0 ≤ η) (b : Bool) :
    (1 - 4 * η) * edgeFactor p b ≤ edgeFactor (smooth η p) b := by
  cases b <;> simp only [edgeFactor, Bool.false_eq_true, if_false, if_true, smooth] <;>
    nlinarith

/-- Finite-product comparison, proved explicitly to expose the only multiplicative step. -/
theorem scaled_product_le {ι : Type*} (s : Finset ι) (c : ℝ) (f g : ι → ℝ)
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, c * f i ≤ g i) :
    c ^ s.card * (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  revert hf hg
  induction s using Finset.induction_on with
  | empty => intro hf hg; simp
  | @insert a s ha ih =>
    intro hf hg
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : c * f a ≤ g a := hg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, c * f i ≤ g i :=
      fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hleft : 0 ≤ c ^ s.card * (∏ i ∈ s, f i) :=
      mul_nonneg (pow_nonneg hc _) (Finset.prod_nonneg hfs)
    have hright : 0 ≤ g a := le_trans (mul_nonneg hc hfa) hga
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    calc
      c ^ (s.card + 1) * (f a * ∏ i ∈ s, f i) =
          (c * f a) * (c ^ s.card * ∏ i ∈ s, f i) := by rw [pow_succ]; ring
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul hga (ih hfs hgs) hleft hright

theorem siteLikelihood_nonneg {Edge Assignment Site : Type*}
    (edges : Finset Edge) (assignments : Finset Assignment)
    (flips : Site → Assignment → Edge → Bool)
    (weights : Site → Assignment → ℝ) (p : Edge → ℝ) (s : Site)
    (hw : ∀ a ∈ assignments, 0 ≤ weights s a)
    (hp : ∀ e ∈ edges, 0 ≤ p e ∧ p e ≤ 1 / 2) :
    0 ≤ siteLikelihood edges assignments flips weights p s := by
  apply Finset.sum_nonneg
  intro a ha
  apply mul_nonneg (hw a ha)
  apply Finset.prod_nonneg
  intro e he
  exact edgeFactor_nonneg (p e) (hp e he).1 (hp e he).2 (flips s a e)

theorem siteLikelihood_smooth {Edge Assignment Site : Type*}
    (edges : Finset Edge) (assignments : Finset Assignment)
    (flips : Site → Assignment → Edge → Bool)
    (weights : Site → Assignment → ℝ) (p : Edge → ℝ) (s : Site) (η : ℝ)
    (hw : ∀ a ∈ assignments, 0 ≤ weights s a)
    (hp : ∀ e ∈ edges, 0 ≤ p e ∧ p e ≤ 1 / 2)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 4) :
    (1 - 4 * η) ^ edges.card * siteLikelihood edges assignments flips weights p s ≤
      siteLikelihood edges assignments flips weights (fun e => smooth η (p e)) s := by
  unfold siteLikelihood
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hprod := scaled_product_le edges (1 - 4 * η)
    (fun e => edgeFactor (p e) (flips s a e))
    (fun e => edgeFactor (smooth η (p e)) (flips s a e))
    (by linarith)
    (fun e he => edgeFactor_nonneg (p e) (hp e he).1 (hp e he).2 (flips s a e))
    (fun e _ => edgeFactor_smooth η (p e) hη (flips s a e))
  calc
    (1 - 4 * η) ^ edges.card * (weights s a * ∏ e ∈ edges, edgeFactor (p e) (flips s a e)) =
      weights s a * ((1 - 4 * η) ^ edges.card * ∏ e ∈ edges, edgeFactor (p e) (flips s a e)) := by ring
    _ ≤ weights s a * ∏ e ∈ edges, edgeFactor (smooth η (p e)) (flips s a e) :=
      mul_le_mul_of_nonneg_left hprod (hw a ha)

-- BEGIN TARGET likelihood_smoothing
theorem likelihood_smoothing {Edge Assignment Site : Type*}
    (edges : Finset Edge) (assignments : Finset Assignment) (sites : Finset Site)
    (flips : Site → Assignment → Edge → Bool)
    (weights : Site → Assignment → ℝ) (p : Edge → ℝ) (η : ℝ)
    (hw : ∀ s ∈ sites, ∀ a ∈ assignments, 0 ≤ weights s a)
    (hp : ∀ e ∈ edges, 0 ≤ p e ∧ p e ≤ 1 / 2)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 4) :
    (1 - 4 * η) ^ (edges.card * sites.card) *
        likelihood edges assignments sites flips weights p ≤
      likelihood edges assignments sites flips weights (fun e => smooth η (p e)) := by
  have h := scaled_product_le sites ((1 - 4 * η) ^ edges.card)
    (siteLikelihood edges assignments flips weights p)
    (siteLikelihood edges assignments flips weights (fun e => smooth η (p e)))
    (pow_nonneg (by linarith) _)
    (fun s hs => siteLikelihood_nonneg edges assignments flips weights p s (hw s hs) hp)
    (fun s hs => siteLikelihood_smooth edges assignments flips weights p s η (hw s hs) hp hη hη')
  simpa only [likelihood, ← pow_mul] using h
-- END TARGET likelihood_smoothing

-- BEGIN TARGET logarithmic_smoothing
theorem logarithmic_smoothing (L L' c : ℝ) (N : ℕ) (hL : 0 < L) (hc : 0 < c)
    (hbound : c ^ N * L ≤ L') :
    -Real.log L' ≤ -Real.log L - (N : ℝ) * Real.log c := by
  have hlog := Real.log_le_log (mul_pos (pow_pos hc N) hL) hbound
  rw [Real.log_mul (ne_of_gt (pow_pos hc N)) (ne_of_gt hL), Real.log_pow] at hlog
  linarith
-- END TARGET logarithmic_smoothing

theorem log_shrink_bound (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1 / 8) :
    -Real.log (1 - 4 * η) ≤ 8 * η := by
  have hx : 0 < 1 - 4 * η := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : (1 - 4 * η)⁻¹ ≤ 1 + 8 * η := by
    rw [← one_div]
    apply (div_le_iff₀ hx).2
    nlinarith [mul_nonneg hη (show 0 ≤ 1 - 8 * η by linarith)]
  linarith

-- BEGIN TARGET smoothing_tolerance
theorem smoothing_tolerance {Edge Assignment Site : Type*}
    (edges : Finset Edge) (assignments : Finset Assignment) (sites : Finset Site)
    (flips : Site → Assignment → Edge → Bool)
    (weights : Site → Assignment → ℝ) (p : Edge → ℝ) (τ : ℝ)
    (hw : ∀ s ∈ sites, ∀ a ∈ assignments, 0 ≤ weights s a)
    (hp : ∀ e ∈ edges, 0 ≤ p e ∧ p e ≤ 1 / 2)
    (hL : 0 < likelihood edges assignments sites flips weights p) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      (∀ e ∈ edges, 0 < smooth η (p e) ∧ smooth η (p e) < 1 / 2) ∧
      -Real.log (likelihood edges assignments sites flips weights (fun e => smooth η (p e))) <
        -Real.log (likelihood edges assignments sites flips weights p) + τ := by
  let N : ℕ := edges.card * sites.card
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hden : 0 < 8 * ((N : ℝ) + 1) := by linarith
  let η : ℝ := min (1 / 8) (τ / (8 * ((N : ℝ) + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hτ hden)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hητ : η * (8 * ((N : ℝ) + 1)) ≤ τ :=
    (le_div_iff₀ hden).1 (min_le_right _ _)
  have hη4 : η < 1 / 4 := by linarith
  have hbound := likelihood_smoothing edges assignments sites flips weights p η hw hp hη.le hη4.le
  have hlog := logarithmic_smoothing
    (likelihood edges assignments sites flips weights p)
    (likelihood edges assignments sites flips weights (fun e => smooth η (p e)))
    (1 - 4 * η) N hL (by linarith) hbound
  have hshrink := mul_le_mul_of_nonneg_left (log_shrink_bound η hη.le hη8) hN
  refine ⟨η, hη, hη4, ?_, ?_⟩
  · intro e he
    have hi := smooth_interval η (p e) hη.le hη4.le (hp e he).1 (hp e he).2
    constructor <;> linarith [hi.1, hi.2]
  · nlinarith
-- END TARGET smoothing_tolerance

end LikelihoodGap
