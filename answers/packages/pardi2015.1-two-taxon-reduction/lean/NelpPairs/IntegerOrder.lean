import NelpPairs.Defs
import NelpPairs.IntegerBound
import NelpPairs.IntegerVertex

namespace NelpPairs.Arith

open Finset Matrix Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def coeff (s t : Finset ι) : ι → ℝ :=
  (fun i => if i ∈ t then 1 else 0) - (fun i => if i ∈ s then 1 else 0)

omit [Fintype ι] in
private lemma coeff_digit (s t : Finset ι) (i : ι) : Digit (coeff s t i) := by
  simp only [coeff, Pi.sub_apply, Digit]
  split_ifs <;> norm_num

private lemma coeff_eval (s t : Finset ι) (x : ι → ℝ) :
    coeff s t ⬝ᵥ x = (∑ i ∈ t, x i) - ∑ i ∈ s, x i := by
  rw [coeff, sub_dotProduct]
  simp [dotProduct, ite_mul, sum_ite_mem]

variable (w : ι → ℝ)

private abbrev Row := {p : Finset ι × Finset ι // ∑ i ∈ p.1, w i ≤ ∑ i ∈ p.2, w i}

private noncomputable def rhs (p : Row w) : ℝ :=
  if ∑ i ∈ p.val.1, w i < ∑ i ∈ p.val.2, w i then 1 else 0

private def row (p : Row w) := coeff p.val.1 p.val.2

private lemma rescale : ∃ x, ∀ p : Row w, rhs w p ≤ row w p ⬝ᵥ x := by
  have he : ∀ᶠ c : ℝ in atTop, ∀ p : Row w, rhs w p ≤ row w p ⬝ᵥ (c • w) := by
    apply eventually_all.mpr
    rintro ⟨⟨s, t⟩, h⟩
    simp only [dotProduct_smul, smul_eq_mul, row, coeff_eval, rhs]
    split
    next hlt =>
      exact (tendsto_id.atTop_mul_const (sub_pos.mpr hlt)).eventually (eventually_ge_atTop 1)
    next hlt =>
      rw [le_antisymm h (not_lt.mp hlt), sub_self]
      exact Eventually.of_forall fun t => by simp
  obtain ⟨c, hc⟩ := he.exists
  exact ⟨_, hc⟩

private lemma compare_sums (x : ι → ℝ) (hx : ∀ p : Row w, rhs w p ≤ row w p ⬝ᵥ x)
    (s t : Finset ι) : (∑ i ∈ s, x i ≤ ∑ i ∈ t, x i) ↔ ∑ i ∈ s, w i ≤ ∑ i ∈ t, w i := by
  constructor
  · contrapose!
    intro h
    have hh := hx ⟨(t, s), h.le⟩
    simp only [row, coeff_eval, rhs, ite_eq_left h] at hh
    linarith
  · intro h
    have hh := hx ⟨(s, t), h⟩
    simp only [row, coeff_eval, rhs] at hh
    split at hh <;> linarith

private lemma positive (hw : ∀ i, 0 < w i) (x : ι → ℝ)
    (hx : ∀ p : Row w, rhs w p ≤ row w p ⬝ᵥ x) (i : ι) : 0 < x i := by
  simpa [not_le, hw] using (not_congr (compare_sums w x hx {i} ∅)).mpr (by simp [not_le, hw])

/-- Each comparison of subset sums gives a homogeneous constraint. A strict
comparison has right-hand side one in the rescaled feasible set. -/
private lemma integer_vector (hw : ∀ i, 0 < w i) :
    ∃ x : ι → ℝ, (∀ i, ∃ a : ℕ, 0 < a ∧ x i = (a : ℝ) ∧
      a ^ 2 ≤ Fintype.card ι ^ Fintype.card ι) ∧
      ∀ s t : Finset ι, (∑ i ∈ s, x i ≤ ∑ i ∈ t, x i) ↔ ∑ i ∈ s, w i ≤ ∑ i ∈ t, w i := by
  obtain ⟨x, B, hx, hu, hB⟩ :=
    tight_basis (row w) (rhs w) (rescale w) (positive w hw)
  have hA : ∀ i j, Digit (B i j) := by
    intro i j
    obtain ⟨r, hr, _⟩ := hB i
    rw [hr]
    exact coeff_digit _ _ _
  have hb : ∀ i, Digit ((B *ᵥ x) i) := by
    intro i
    obtain ⟨r, hr, he⟩ := hB i
    change Digit (B i ⬝ᵥ x)
    rw [hr, ← he]
    unfold rhs Digit
    split <;> simp
  obtain ⟨c, hc, hi⟩ := cramer_bound B x (positive w hw x hx) hu hA hb
  refine ⟨fun i => c * x i, hi, fun s t => ?_⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_le_mul_iff_right₀ hc]
  exact compare_sums w x hx s t

/-- A common relabelling of the lengths, additive on each sum indexed by a
subset of the edge-length choices and strictly increasing on these sums. -/
lemma integer_order (hw : ∀ i, 0 < w i) :
    ∃ f : ℝ → ℝ, Function.Injective f ∧
      (∀ i, ∃ a : ℕ, 0 < a ∧ f (w i) = (a : ℝ) ∧ a ^ 2 ≤ Fintype.card ι ^ Fintype.card ι) ∧
      (∀ s : Finset ι, f (∑ i ∈ s, w i) = ∑ i ∈ s, f (w i)) ∧
      ∀ s t : Finset ι, f (∑ i ∈ s, w i) ≤ f (∑ i ∈ t, w i) ↔ ∑ i ∈ s, w i ≤ ∑ i ∈ t, w i := by
  classical
  obtain ⟨x, hx, hcmp⟩ := integer_vector w hw
  let P (u : ℝ) (s : Finset ι) := ∑ i ∈ s, w i = u
  -- Negative values off the set of subset sums give an injective extension to ℝ.
  let f (u : ℝ) := if h : ∃ s, P u s then ∑ i ∈ h.choose, x i else -Real.exp u
  have hs (s : Finset ι) : f (∑ i ∈ s, w i) = ∑ i ∈ s, x i := by
    have h : ∃ t, P (∑ i ∈ s, w i) t := ⟨s, rfl⟩
    have he : ∑ i ∈ h.choose, w i = ∑ i ∈ s, w i := h.choose_spec
    dsimp [f]
    rw [dite_eq_left h]
    exact le_antisymm ((hcmp _ _).mpr he.le) ((hcmp _ _).mpr he.ge)
  have hi (i : ι) : f (w i) = x i := by simpa using hs {i}
  have hnn (u : ℝ) (hu : ∃ s, P u s) : 0 ≤ f u := by
    obtain ⟨s, rfl⟩ := hu
    rw [hs]
    refine Finset.sum_nonneg fun i _ => ?_
    obtain ⟨a, _, ha, _⟩ := hx i
    rw [ha]
    positivity
  have hneg (u : ℝ) (hu : ¬∃ s, P u s) : f u < 0 := by
    simp [f, hu, Real.exp_pos]
  refine ⟨f, ?_, ?_, ?_, fun s t => ?_⟩
  · intro u v huv
    by_cases hu : ∃ s, P u s
    · by_cases hv : ∃ s, P v s
      · obtain ⟨s, rfl⟩ := hu
        obtain ⟨t, rfl⟩ := hv
        rw [hs, hs] at huv
        exact le_antisymm ((hcmp _ _).mp huv.le) ((hcmp _ _).mp huv.ge)
      · exact False.elim ((hneg v hv).not_ge (huv ▸ hnn u hu))
    · by_cases hv : ∃ s, P v s
      · exact False.elim ((hneg u hu).not_ge (huv.symm ▸ hnn v hv))
      · simpa [f, hu, hv] using huv
  · intro i
    rw [hi]
    exact hx i
  · intro s
    simp only [hs, hi]
  · rw [hs, hs]
    exact hcmp s t

end NelpPairs.Arith
