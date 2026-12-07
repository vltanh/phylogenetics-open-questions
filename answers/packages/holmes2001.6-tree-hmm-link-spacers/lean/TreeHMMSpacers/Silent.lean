module

public import TreeHMMSpacers.Defs

public section

open scoped BigOperators
open Filter Matrix

namespace TreeHMMSpacers

/-- A finite silent transition matrix with decaying powers has a unique continuation value. -/
theorem silent_solution_unique {I : Type} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ)
    (hQ : ∀ i j, Tendsto (fun n : ℕ => (Q ^ n) i j) atTop (nhds 0))
    (b x y : I → ℝ) (hx : x = Q *ᵥ x + b) (hy : y = Q *ᵥ y + b) :
    x = y := by
  let v := x - y
  have hfix : Q *ᵥ v = v := by
    unfold v
    rw [Matrix.mulVec_sub]
    ext i
    have hxi : x i = (Q *ᵥ x) i + b i := congrFun hx i
    have hyi : y i = (Q *ᵥ y) i + b i := congrFun hy i
    change (Q *ᵥ x) i - (Q *ᵥ y) i = x i - y i
    linarith
  have hpow (n : ℕ) : Q ^ n *ᵥ v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hfix, ih]
  have ht (i : I) : Tendsto (fun n : ℕ => (Q ^ n *ᵥ v) i) atTop (nhds 0) := by
    simpa [Matrix.mulVec, dotProduct] using
      (tendsto_finsetSum Finset.univ fun j _ => (hQ i j).mul_const (v j))
  funext i
  have hconst : Tendsto (fun _ : ℕ => v i) atTop (nhds 0) := by
    simpa only [hpow] using ht i
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- The silent continuation equation has a solution for every advancing payoff. -/
theorem silent_solution_exists_unique {I : Type} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ)
    (hQ : ∀ i j, Tendsto (fun n : ℕ => (Q ^ n) i j) atTop (nhds 0))
    (b : I → ℝ) : ∃! x, x = Q *ᵥ x + b := by
  let L : (I → ℝ) →ₗ[ℝ] (I → ℝ) := (1 - Q).mulVecLin
  have hL (u v : I → ℝ) : L u = v ↔ u = Q *ᵥ u + v := by
    change (1 - Q) *ᵥ u = v ↔ _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm v]
  have hinj : Function.Injective L := by
    intro x y hxy
    exact silent_solution_unique Q hQ (L y) x y ((hL _ _).mp hxy) ((hL _ _).mp rfl)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) b
  exact ⟨x, (hL _ _).mp hx, fun y hy =>
    silent_solution_unique Q hQ b y x hy ((hL _ _).mp hx)⟩

end TreeHMMSpacers
