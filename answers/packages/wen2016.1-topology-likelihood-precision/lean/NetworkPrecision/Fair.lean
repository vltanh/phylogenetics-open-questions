module

public import NetworkPrecision.Domination

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

lemma product_bound {ι : Type} (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (s : Finset ι) :
    |(∏ i ∈ s, p i) - ∏ i ∈ s, q i| ≤ ∑ i ∈ s, |p i - q i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have t := prod_le_one₀ (s := s) (f := p) (fun i _ => (hp i).1) (fun i _ => (hp i).2)
    have t₀ := prod_nonneg (s := s) (f := p) (fun i _ => (hp i).1)
    rw [show p a * _ - q a * _ =
      (p a - q a) * (∏ i ∈ s, p i) + q a * ((∏ i ∈ s, p i) - ∏ i ∈ s, q i) from by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg t₀, abs_of_nonneg (hq a).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) t)
      ((mul_le_of_le_one_left (abs_nonneg _) (hq a).2).trans ih)

omit [Fintype X] [DecidableEq X] in
lemma prod_union (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (ht : ∀ e : Edge N, 0 < t e.1.1 e.1.2) :
    1 - ∏ e : Edge N, (1 - Real.exp (-t e.1.1 e.1.2)) ≤
      ∑ e : Edge N, Real.exp (-t e.1.1 e.1.2) := by
  have h := product_bound (fun _ : Edge N => 1)
    (fun e => 1-Real.exp (-t e.1.1 e.1.2)) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (fun e => ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht e).le)),
      sub_le_self _ (Real.exp_pos _).le⟩) univ
  simp only [prod_const_one, sub_sub_cancel, abs_of_pos (Real.exp_pos _)] at h
  exact (le_abs_self _).trans h

/-- `thm:tv` Fair inheritance admits the full product and union bounds. -/
theorem Proof.finite_length_coupling (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2) :
    switchTV N length ≤ 1 - ∏ e : Edge N, (1 - Real.exp (-length e.1.1 e.1.2)) ∧
      1 - ∏ e : Edge N, (1 - Real.exp (-length e.1.1 e.1.2)) ≤
        ∑ e : Edge N, Real.exp (-length e.1.1 e.1.2) := by
  have ht : ∀ e : Edge N, 0 ≤ length e.1.1 e.1.2 := fun e => (hpos e).le
  have j := (Proof.weighted_law N length ht _ (half_legal n)).2.2.1
  rw [mass_half, switched_half] at j
  exact ⟨j.trans (sub_le_sub_left (protected_le N length ht).1 _), prod_union N length hpos⟩

/-- `cor:marginal` Any topology has the same uniform absolute guarantee. -/
theorem Proof.marginal_switch_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (g : Clades X) :
    |topologyMass N length g - switchMass N g| ≤
      ∑ e : Edge N, Real.exp (-length e.1.1 e.1.2) := by
  have ht : ∀ e : Edge N, 0 ≤ length e.1.1 e.1.2 := fun e => (hpos e).le
  have j := (Proof.weighted_law N length ht _ (half_legal n)).2.2.2 g
  rw [mass_half, switched_half] at j
  exact (j.trans (sub_le_sub_left (protected_le N length ht).1 _)).trans
    (Proof.finite_length_coupling N length hpos).2

end
end NetworkPrecision
