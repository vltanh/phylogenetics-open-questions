import OptimizationDepth.Defs

open scoped BigOperators Classical
open Set

noncomputable section

namespace OptimizationDepth

/-- A compatible projection cannot lower the best available log likelihood valley. -/
theorem projection_height {X V : Type} [Finite X] [Finite V] (adj : V → V → Prop)
    (joint : X → X → Prop) (forget : X → V) (f : V → ℝ) (ell : X → ℝ)
    (x : X) (B : Set V) (B' : Set X) (hB : forget x ∉ B)
    (hp : projects joint adj forget) (hdom : ∀ z, ell z ≤ f (forget z))
    (hgoal : ∀ y ∈ B', forget y ∈ B) (hreach : reachable joint x B') :
    height joint ell x B' ≤ height adj f (forget x) B := by
  sorry

/-- With a matched optimum at the start, projection gives the depth obstruction. -/
theorem projection_depth {X V : Type} [Finite X] [Finite V] (adj : V → V → Prop)
    (joint : X → X → Prop) (forget : X → V) (f : V → ℝ) (ell : X → ℝ)
    (x : X) (B : Set V) (B' : Set X) (hB : forget x ∉ B)
    (hp : projects joint adj forget) (hdom : ∀ z, ell z ≤ f (forget z))
    (hgoal : ∀ y ∈ B', forget y ∈ B) (hreach : reachable joint x B') :
    max 0 (depth adj f (forget x) B - (f (forget x) - ell x))
      ≤ depth joint ell x B' := by
  sorry

/-- The finite-temperature escape probability bound for a separated basin. -/
theorem metropolis_exit {X : Type} [Fintype X] (Q : X → X → ℝ)
    (hQ : stochastic Q) (hsym : ∀ x y, Q x y = Q y x) (f : X → ℝ) (β : ℝ)
    (hβ : 0 ≤ β) (A B : Set X) (x : X) (hx : x ∈ A) (hAB : Disjoint A B)
    (h : ℝ) (hfloor : ∀ u ∈ A, ∀ v ∉ A, 0 < Q u v → f v ≤ h) (m : ℕ) :
    hit (transition Q f β) B m x ≤
      (m : ℝ) * flux Q A * Real.exp (-β * (f x - h)) := by
  sorry

/-- Interval bounds at one threshold have path and separation certificates. -/
theorem threshold_certificate {V : Type} (adj : V → V → Prop)
    (f L U : V → ℝ) (hbounds : ∀ v, L v ≤ f v ∧ f v ≤ U v)
    (s : V) (B : Set V) (h : ℝ) :
    (existsAtHeight adj L s B h → existsAtHeight adj f s B h) ∧
    (¬ existsAtHeight adj U s B h → ¬ existsAtHeight adj f s B h) := by
  sorry

/-- Sharp interval range for the depth, accounting for the anchor once. -/
theorem sharp_intervals {V : Type} [Finite V] (adj : V → V → Prop)
    (L U : V → ℝ) (hle : ∀ v, L v ≤ U v) (s : V) (B : Set V)
    (hB : s ∉ B) (hreach : reachable adj s B) :
    let lo := max 0 (L s - tailHeight adj U s B)
    let hi := max 0 (U s - tailHeight adj L s B)
    (∀ f : V → ℝ, (∀ v, L v ≤ f v ∧ f v ≤ U v) → depth adj f s B ∈ Icc lo hi) ∧
    (∃ f : V → ℝ, (∀ v, L v ≤ f v ∧ f v ≤ U v) ∧ depth adj f s B = lo) ∧
    (∃ f : V → ℝ, (∀ v, L v ≤ f v ∧ f v ≤ U v) ∧ depth adj f s B = hi) := by
  sorry

/-- The exact synthetic Jukes–Cantor gate requires a strict drop. -/
theorem quartet_grid_depth :
    depth topoMove gridProfile 1 {2} = 0 ∧
    height carriedMove score (1,0) {(2,1)} = score (1,1) ∧
    0 < depth carriedMove score (1,0) {(2,1)} := by
  sorry

end OptimizationDepth
