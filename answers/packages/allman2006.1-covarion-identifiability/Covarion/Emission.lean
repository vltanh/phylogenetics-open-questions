import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith

/-! Identifying a deterministic observation map and its pendant time from a
conditional probability table in the coordinates of a recovered generator. -/
namespace Covarion

open Matrix
open scoped BigOperators

variable {H B : Type*} [Fintype H] [DecidableEq H] [DecidableEq B]

def emission (f : H → B) : Matrix H B ℝ :=
  fun h b => if f h = b then 1 else 0

omit [Fintype H] [DecidableEq H] in
theorem emission_injective : Function.Injective (emission (H := H) (B := B)) := by
  intro f g eq
  funext h
  by_contra ne
  have e := congrFun (congrFun eq h) (f h)
  simp [emission, Ne.symm ne] at e

noncomputable def flow (Q : Matrix H H ℝ) (t : ℝ) : Matrix H H ℝ :=
  NormedSpace.exp ℝ (t • Q)

theorem flow_add (Q : Matrix H H ℝ) (s t : ℝ) :
    flow Q (s + t) = flow Q s * flow Q t := by
  unfold flow
  rw [add_smul]
  exact Matrix.exp_add_of_commute ℝ _ _ (((Commute.refl Q).smul_left s).smul_right t)

omit [DecidableEq B] in
private theorem flow_cancel (Q : Matrix H H ℝ) (t : ℝ) {U V : Matrix H B ℝ}
    (h : flow Q t * U = flow Q t * V) : U = V := by
  have h' := congrArg (fun W : Matrix H B ℝ => flow Q (-t) * W) h
  change flow Q (-t) * (flow Q t * U) = flow Q (-t) * (flow Q t * V) at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← flow_add, neg_add_cancel] at h'
  simpa [flow] using h'

omit [DecidableEq H] in
theorem pooled_entry_pos {M : Matrix H H ℝ} (hM : ∀ i j, 0 < M i j)
    {g : H → B} (hg : Function.Surjective g) (i : H) (b : B) :
    0 < (M * emission g) i b := by
  obtain ⟨j, hj⟩ := hg b
  rw [Matrix.mul_apply]
  apply Finset.sum_pos'
  · intro k _
    by_cases hk : g k = b <;> simp [emission, hk, (hM i k).le]
  · exact ⟨j, Finset.mem_univ _, by simpa [emission, hj] using hM i j⟩

omit [DecidableEq H] in
private theorem cannot_mix [Nonempty H] [Nontrivial B] {M : Matrix H H ℝ}
    (positive : ∀ i j, 0 < M i j) {f g : H → B} (onto : Function.Surjective g)
    (eq : emission f = M * emission g) : False := by
  let i : H := Classical.choice ‹Nonempty H›
  obtain ⟨b, hb⟩ := exists_ne (f i)
  have h := pooled_entry_pos positive onto i b
  rw [← eq] at h
  simp [emission, Ne.symm hb] at h

/-- The only analytic input on the generator is positivity of its transition
kernel at positive times. No genericity, distinct stationary weights, or fixed
class-to-base labeling is needed here. -/
theorem time_and_emission [Nonempty H] [Nontrivial B]
    (Q : Matrix H H ℝ) (positive : ∀ d > 0, ∀ i j, 0 < flow Q d i j)
    {f g : H → B} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {s t : ℝ} (same : flow Q s * emission f = flow Q t * emission g) :
    s = t ∧ f = g := by
  have exclude {a b : ℝ} {l r : H → B} (onto : Function.Surjective r)
      (eq : flow Q a * emission l = flow Q b * emission r) (lt : a < b) : False := by
    have split : flow Q b = flow Q a * flow Q (b - a) := by
      rw [← flow_add, add_sub_cancel]
    rw [split, Matrix.mul_assoc] at eq
    exact cannot_mix (positive _ (sub_pos.mpr lt)) onto (flow_cancel Q a eq)
  rcases lt_trichotomy s t with lt | rfl | gt
  · exact False.elim (exclude hg same lt)
  · exact ⟨rfl, emission_injective (flow_cancel Q s same)⟩
  · exact False.elim (exclude hf same.symm gt)

omit [DecidableEq H] in
/-- A positive self-transition already forces any two deterministic maps
related by mixing to agree. -/
theorem pooled_map_eq {M : Matrix H H ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (diag : ∀ i, 0 < M i i) {f g : H → B} (mix : emission f = M * emission g) :
    f = g := by
  funext i
  by_contra ne
  have e := congrFun (congrFun mix i) (g i)
  have pos : 0 < (M * emission g) i (g i) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_pos'
    · intro j _
      by_cases h : g j = g i <;> simp [emission, h, hm i j]
    · exact ⟨i, Finset.mem_univ _, by simpa [emission] using diag i⟩
  simp [emission, ne] at e
  linarith

omit [DecidableEq H] in
private theorem no_stationary_map {M : Matrix H H ℝ} (hm : ∀ i j, 0 ≤ M i j)
    {f : H → B} (cross : ∃ i j, f i ≠ f j ∧ 0 < M i j)
    (fixed : emission f = M * emission f) : False := by
  obtain ⟨i,j,h,edge⟩ := cross
  have e := congrFun (congrFun fixed i) (f j)
  have pos : 0 < (M * emission f) i (f j) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_pos'
    · intro k _
      by_cases hk : f k = f j <;> simp [emission, hk, hm i k]
    · exact ⟨j, Finset.mem_univ _, by simpa [emission] using edge⟩
  simp [emission, h] at e
  linarith

/-- Includes block-diagonal rate mixtures and an isolated invariant class.
A single reachable pair with different true bases is sufficient. -/
theorem time_and_emission_reducible (Q : Matrix H H ℝ) {f g : H → B}
    (nonneg : ∀ d > 0, ∀ i j, 0 ≤ flow Q d i j)
    (diag : ∀ d > 0, ∀ i, 0 < flow Q d i i)
    (cross : ∀ d > 0, ∃ i j, f i ≠ f j ∧ 0 < flow Q d i j)
    {s t : ℝ} (obs : flow Q s * emission f = flow Q t * emission g) :
    s = t ∧ f = g := by
  have split {a b : ℝ} {l r : H → B}
      (eq : flow Q a * emission l = flow Q b * emission r) :
      emission l = flow Q (b-a) * emission r := by
    apply flow_cancel Q a
    rw [← Matrix.mul_assoc, ← flow_add, add_sub_cancel]
    exact eq
  rcases lt_trichotomy s t with h | rfl | h
  · have d := sub_pos.mpr h
    have m := split obs
    obtain rfl := pooled_map_eq (nonneg _ d) (diag _ d) m
    exact False.elim (no_stationary_map (nonneg _ d) (cross _ d) m)
  · exact ⟨rfl, emission_injective (flow_cancel Q s obs)⟩
  · have d := sub_pos.mpr h
    have m := split obs.symm
    obtain rfl := pooled_map_eq (nonneg _ d) (diag _ d) m
    exact False.elim (no_stationary_map (nonneg _ d) (cross _ d) m)

end Covarion
