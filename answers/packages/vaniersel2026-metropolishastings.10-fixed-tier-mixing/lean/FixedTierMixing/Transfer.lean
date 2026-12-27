module

public import FixedTierMixing.Comparison
public import FixedTierMixing.Mixing
public import FixedTierMixing.Metropolis

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

lemma factor_positive (d L B : ℕ) (α A high b : ℝ)
    (ha : 0 ≤ α) (hp : 0 < A) (hh : 0 < high) (hb : 0 < b) :
    0 < comparisonFactor d L B α A high b := by
  have h : 0 < ballBound d L := by
    unfold ballBound
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  unfold comparisonFactor
  positivity

/-- `thm:source` -/
theorem mh_mixing {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (N : V → Finset V) (Q : Kernel V) (q : Markov Q) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (support : Supported N Q δ) (hold : ∀ x, h ≤ Q x x) (law : boundedLaw μ lo hi)
    (d L : ℕ) (g : MoveGraph N d) (J : T → V) (routes : Routes N J L)
    (K U : Kernel T) (k : Markov K) (shape : T → Finset T)
    (B : ℕ) (α A : ℝ) (ha : 0 ≤ α) (hp : 0 < A)
    (lift : TreeLift N J K U shape B α) (tree : Comparison K (unitMass T) A) :
    let R := comparisonFactor d L B α A hi (lo * δ)
    Reversible (metropolis Q μ) μ ∧ Comparison (metropolis Q μ) μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv (metropolis Q μ) μ t x ≤ ε := by
  intro R
  have pos (x) := hl.trans_le (law.2 x).1
  obtain ⟨p,stay,_⟩ := metropolis_law Q q μ pos
  have low : EdgeFloor (metropolis Q μ) μ N (lo * δ) := by
    intro x y hy
    have ne : x ≠ y := by
      rintro rfl
      exact support.distinct x hy
    exact flow_floor Q μ pos lo δ (fun u => (law.2 u).1) hd.le x y ne
      (support.proposal x y hy) (support.proposal y x (g.symm _ _ hy))
  have cmp : Comparison (metropolis Q μ) μ R :=
    master_comparison N _ μ p _ hi (mul_pos hl hd) hu.le low (fun x => (law.2 x).2)
      d L g J routes K U k shape B α A ha hp.le lift tree
  have hr : 0 < R := factor_positive d L B α A hi _ ha hp hu (mul_pos hl hd)
  refine ⟨p,cmp,?_⟩
  intro ε he t ht x
  apply tv_mixing _ μ p law.1 R h ε cmp hr hh he (fun y => (hold y).trans (stay y)) t x
  have hx := pos x
  refine le_trans ?_ ht
  have den : 4 * lo * ε^2 ≤ 4 * μ x * ε^2 := by
    gcongr
    exact (law.2 x).1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (by positivity) den)) (by positivity)

end FixedTierMixing.Proof
