module

public import LikelihoodFaces.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

universe uV uE uX uS

open scoped BigOperators

namespace LikelihoodFaces

variable {E : Type uE} [Fintype E] [DecidableEq E]

/-- Edge cut probabilities are in the closed unit cube. -/
def InCube (q : E → ℝ) : Prop := ∀ e, 0 ≤ q e ∧ q e ≤ 1

/-- Edges deleted with certainty. -/
noncomputable def forced (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => q e = 1)

/-- Edges deleted with positive probability. -/
noncomputable def possible (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => 0 < q e)

/-- Probability of exactly the deletion set D. -/
noncomputable def weight (q : E → ℝ) (D : Finset E) : ℝ :=
  (∏ e ∈ D, q e) * ∏ e ∈ Dᶜ, (1 - q e)

lemma weight_nonneg {q : E → ℝ} (hq : InCube q) (D : Finset E) :
    0 ≤ weight q D := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun e _ => (hq e).1)
  · exact Finset.prod_nonneg (fun e _ => sub_nonneg.mpr (hq e).2)

lemma weights_sum (q : E → ℝ) : ∑ D : Finset E, weight q D = 1 := by
  calc
    ∑ D : Finset E, weight q D = ∏ e, (q e + (1 - q e)) := by
      simpa only [weight] using (Fintype.prod_add q (fun e => 1 - q e)).symm
    _ = 1 := Finset.prod_eq_one (fun _ _ => by ring)

lemma weight_pos_iff {q : E → ℝ} (hq : InCube q) (D : Finset E) :
    0 < weight q D ↔ forced q ⊆ D ∧ D ⊆ possible q := by
  constructor
  · intro hp
    change 0 < (∏ e ∈ D, q e) * ∏ e ∈ Dᶜ, (1 - q e) at hp
    have hnon1 : 0 ≤ ∏ e ∈ D, q e := Finset.prod_nonneg (fun e _ => (hq e).1)
    have hnon2 : 0 ≤ ∏ e ∈ Dᶜ, (1 - q e) :=
      Finset.prod_nonneg (fun e _ => sub_nonneg.mpr (hq e).2)
    have hprod1 : 0 < ∏ e ∈ D, q e := by nlinarith
    have hprod2 : 0 < ∏ e ∈ Dᶜ, (1 - q e) := by nlinarith
    constructor
    · intro e he
      have heq : q e = 1 := (Finset.mem_filter.mp he).2
      by_contra hnot
      have hz : ∏ e ∈ Dᶜ, (1 - q e) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_compl.mpr hnot) (by simp [heq])
      linarith
    · intro e he
      have hn : q e ≠ 0 := by
        intro hz
        have : ∏ e ∈ D, q e = 0 := Finset.prod_eq_zero he hz
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, lt_of_le_of_ne (hq e).1 (Ne.symm hn)⟩
  · rintro ⟨hforced, hpossible⟩
    apply mul_pos
    · exact Finset.prod_pos (fun e he => (Finset.mem_filter.mp (hpossible he)).2)
    · apply Finset.prod_pos
      intro e he
      have hn : q e ≠ 1 := by
        intro heq
        exact (Finset.mem_compl.mp he) (hforced (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heq⟩))
      exact sub_pos.mpr (lt_of_le_of_ne (hq e).2 hn)

lemma forced_subset_possible {q : E → ℝ} : forced q ⊆ possible q := by
  intro e he
  have heq : q e = 1 := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [heq]⟩

/-- A cube corner: its edges are deleted with probabilities zero or one. -/
def corner (D : Finset E) (e : E) : ℝ := if e ∈ D then 1 else 0

lemma corner_inCube (D : Finset E) : InCube (corner D) := by
  intro e
  simp only [corner]
  split_ifs <;> norm_num

lemma forced_corner (D : Finset E) : forced (corner D) = D := by
  ext e
  simp [forced, corner]

lemma possible_corner (D : Finset E) : possible (corner D) = D := by
  ext e
  constructor
  · intro he
    have hp : 0 < corner D e := (Finset.mem_filter.mp he).2
    by_contra hn
    simpa [corner, hn] using hp
  · intro he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [corner, he]⟩

lemma weight_corner_self (D : Finset E) : weight (corner D) D = 1 := by
  simp only [weight, corner]
  have ha : (∏ e ∈ D, if e ∈ D then (1 : ℝ) else 0) = 1 := by
    apply Finset.prod_eq_one
    intro e he
    simp [he]
  have hb : (∏ e ∈ Dᶜ, (1 - if e ∈ D then (1 : ℝ) else 0)) = 1 := by
    apply Finset.prod_eq_one
    intro e he
    simp [Finset.mem_compl.mp he]
  rw [ha, hb]
  norm_num

lemma weight_corner_other (D C : Finset E) (h : C ≠ D) : weight (corner D) C = 0 := by
  apply le_antisymm _ (weight_nonneg (corner_inCube D) C)
  by_contra hn
  have hp : 0 < weight (corner D) C := lt_of_not_ge hn
  obtain ⟨ha, hb⟩ := (weight_pos_iff (corner_inCube D) C).mp hp
  rw [forced_corner] at ha
  rw [possible_corner] at hb
  exact h (Finset.Subset.antisymm hb ha)

end LikelihoodFaces
