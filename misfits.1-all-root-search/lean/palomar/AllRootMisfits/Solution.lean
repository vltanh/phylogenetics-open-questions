module

public import AllRootMisfits.Main

@[expose] public section

namespace AllRootMisfitsChallenge
open AllRootMisfits
open scoped BigOperators
variable {α : Type*} [DecidableEq α]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Lemma 1: unrestricted internal-edge optimum. Source-reviewed, uncompiled proof wrapper. -/
theorem unrooted_optimal (t : Tree α) :
    (∀ x : Extension t, (fitch t).score ≤ internalCost t x) ∧
    ∃ x : Extension t, internalCost t x = (fitch t).score := by
  exact AllRootMisfits.unrooted_optimal t

/-- Lemma 1: fixed-stem extension optimum. Source-reviewed, uncompiled proof wrapper. -/
theorem stem_optimal (zero : α) (t : Tree α) :
    (∀ x : Extension t, stemCost zero t ≤ boundaryCost t x zero) ∧
    ∃ x : Extension t, boundaryCost t x zero = stemCost zero t := by
  exact AllRootMisfits.stem_optimal zero t

/-- Lemma 1: root-invariant score identity. Source-reviewed, uncompiled proof wrapper. -/
theorem join_score_assoc (s t u : Summary α) :
    (join (join s t) u).score = (join s (join t u)).score := by
  exact AllRootMisfits.join_score_assoc s t u

/-- Theorem 2: cached traversal correctness. Source-reviewed, uncompiled proof wrapper. -/
theorem allScores_correct (zero : α) (l r : Tree α) :
    allScores zero l r = (allRootings l r).map (stemCost zero) := by
  exact AllRootMisfits.allScores_correct zero l r

/-- Lemma 1: root invariance. Source-reviewed, uncompiled proof wrapper. -/
theorem allRootings_score (l r w : Tree α) (hw : w ∈ allRootings l r) :
    (fitch w).score = (fitch (.fork l r)).score := by
  exact AllRootMisfits.allRootings_score l r w hw

/-- Theorem 2: all 2n-3 root edges. Source-reviewed, uncompiled proof wrapper. -/
theorem allRootings_length (l r : Tree α) :
    (allRootings l r).length + 3 = 2 * (leafCount l + leafCount r) := by
  exact AllRootMisfits.allRootings_length l r

/-- Theorem 2: 5n-8 summary merges. Source-reviewed, uncompiled proof wrapper. -/
theorem totalWork_count (l r : Tree α) :
    totalWork l r + 8 = 5 * (leafCount l + leafCount r) := by
  exact AllRootMisfits.totalWork_count l r

/-- Theorem 3: exact individual-root minimum. Source-reviewed, uncompiled proof wrapper. -/
theorem individual_root_minimum (zero : α) (l r : Tree α) :
    (∀ w ∈ allRootings l r, pairLower zero (.fork l r) ≤ stemCost zero w) ∧
    ∃ w ∈ allRootings l r, stemCost zero w = pairLower zero (.fork l r) := by
  exact AllRootMisfits.individual_root_minimum zero l r

/-- Theorem 3: residual binary penalty. Source-reviewed, uncompiled proof wrapper. -/
theorem stem_pairLower_decomposition (zero : α) (t : Tree α) :
    stemCost zero t = pairLower zero t + flexiblePenalty zero t := by
  exact AllRootMisfits.stem_pairLower_decomposition zero t

/-- Theorem 2: taxon-indexed cost matrices. Source-reviewed, uncompiled proof wrapper. -/
theorem matrix_scan_correct {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r : Tree X) (i : I) (j : J) :
    allScores zero (l.map (character i j)) (r.map (character i j)) =
      (allRootings l r).map (fun t => matrixAt zero character t i j) := by
  exact AllRootMisfits.matrix_scan_correct zero character l r i j

/-- Theorem 3: root cost matrix decomposition. Source-reviewed, uncompiled proof wrapper. -/
theorem root_matrix_decomposition {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) :
    matrixAt zero character t =
      fun i j => lowerMatrix zero character l r i j + penaltyMatrix zero character t i j := by
  exact AllRootMisfits.root_matrix_decomposition zero character l r t ht

/-- Theorem 4: exact transportation certificate. Source-reviewed, uncompiled proof wrapper. -/
theorem certificate_optimal (supply : I → ℕ) (demand : J → ℕ)
    (c x : I → J → ℕ) (u : I → ℤ) (v : J → ℤ)
    (h : Certificate supply demand c x u v) : Optimal supply demand c x := by
  exact AllRootMisfits.certificate_optimal supply demand c x u v h

/-- Theorem 4: global all-root optimum. Source-reviewed, uncompiled proof wrapper. -/
theorem all_root_certificate {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r : Tree X)
    (supply : I → ℕ) (demand : J → ℕ)
    (flow : Tree X → I → J → ℕ) (u : Tree X → I → ℤ) (v : Tree X → J → ℤ)
    (cert : ∀ t ∈ allRootings l r,
      Certificate supply demand (matrixAt zero character t) (flow t) (u t) (v t)) :
    let score := fun t => objective (matrixAt zero character t) (flow t)
    let winner := chooseRoot score l r
    winner ∈ allRootings l r ∧
      ∀ t ∈ allRootings l r, ∀ x, Feasible supply demand x →
        objective (matrixAt zero character winner) (flow winner) ≤
          objective (matrixAt zero character t) x := by
  exact AllRootMisfits.all_root_certificate zero character l r supply demand flow u v cert

/-- Theorem 5: exact-baseline interval. Source-reviewed, uncompiled proof wrapper. -/
theorem concrete_optimum_bounds {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (lowerMatrix zero character l r) y ≤ objective (matrixAt zero character t) x ∧
    objective (matrixAt zero character t) x ≤
      objective (lowerMatrix zero character l r) y + ∑ i, supply i := by
  exact AllRootMisfits.concrete_optimum_bounds zero character l r t ht supply demand x y hx hy

/-- Theorem 5: full-mass root sensitivity. Source-reviewed, uncompiled proof wrapper. -/
theorem concrete_root_sensitivity {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t w : Tree X)
    (ht : t ∈ allRootings l r) (hw : w ∈ allRootings l r)
    (supply : I → ℕ) (demand : J → ℕ) (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (matrixAt zero character w) y) :
    objective (matrixAt zero character t) x ≤
      objective (matrixAt zero character w) y + ∑ i, supply i := by
  exact AllRootMisfits.concrete_root_sensitivity zero character l r t w ht hw supply demand x y hx hy

/-- Theorem 5: common-root equality characterization. Source-reviewed, uncompiled proof wrapper. -/
theorem concrete_common_root_iff {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (matrixAt zero character t) x = objective (lowerMatrix zero character l r) y ↔
      ∃ z, Optimal supply demand (lowerMatrix zero character l r) z ∧
        ∀ i j, z i j ≠ 0 →
          (zero ∈ leafStates (t.map (character i j)) →
            zero ∈ (fitch (t.map (character i j))).states) := by
  exact AllRootMisfits.concrete_common_root_iff zero character l r t ht supply demand x y hx hy

/-- Proposition 6: quartet common-root obstruction. Source-reviewed, uncompiled proof wrapper. -/
theorem common_root_obstruction :
    (allRootings quartetLeft quartetRight).map
      (fun t => stemCost (0 : Fin 2) (t.map (singletonZero 0)) +
        stemCost (0 : Fin 2) (t.map (singletonZero 1))) = [4, 3, 3, 4, 4] ∧
    pairLower (0 : Fin 2) (quartet.map (singletonZero 0)) +
      pairLower (0 : Fin 2) (quartet.map (singletonZero 1)) = 2 := by
  exact AllRootMisfits.common_root_obstruction

/-- Proposition 6: sharpness at arbitrary mass. Source-reviewed, uncompiled proof wrapper. -/
theorem sharp_sensitivity (mass : ℕ) :
    (allRootings quartetLeft quartetRight).map
      (fun t => mass * stemCost (0 : Fin 2) (t.map (singletonZero 0))) =
      [2 * mass, mass, 2 * mass, 2 * mass, 2 * mass] := by
  exact AllRootMisfits.sharp_sensitivity mass

/-- Theorem 5: zero-cost destination slack. Source-reviewed, uncompiled proof wrapper. -/
theorem constant_zero_cost {X : Type*} (zero : α) (t : Tree X) :
    stemCost zero (t.map (fun _ => zero)) = 0 := by
  exact AllRootMisfits.constant_zero_cost zero t

/-- Theorem 5: sensitivity with unused target capacity. Source-reviewed, uncompiled proof wrapper. -/
theorem optimal_root_sensitivity_weighted (supply : I → ℕ) (demand : J → ℕ)
    (base p q x y : I → J → ℕ) (cap : I → ℕ)
    (hp : ∀ i j, p i j ≤ cap i)
    (hx : Optimal supply demand (fun i j => base i j + p i j) x)
    (hy : Optimal supply demand (fun i j => base i j + q i j) y) :
    objective (fun i j => base i j + p i j) x ≤
      objective (fun i j => base i j + q i j) y + ∑ i, supply i * cap i := by
  exact AllRootMisfits.optimal_root_sensitivity_weighted supply demand base p q x y cap hp hx hy

/-- Theorem 5: baseline interval with unused target capacity. Source-reviewed, uncompiled proof wrapper. -/
theorem optimum_weighted_bounds (supply : I → ℕ) (demand : J → ℕ)
    (base penalty x y : I → J → ℕ) (cap : I → ℕ)
    (hp : ∀ i j, penalty i j ≤ cap i)
    (hx : Optimal supply demand (fun i j => base i j + penalty i j) x)
    (hy : Optimal supply demand base y) :
    objective base y ≤ objective (fun i j => base i j + penalty i j) x ∧
    objective (fun i j => base i j + penalty i j) x ≤
      objective base y + ∑ i, supply i * cap i := by
  exact AllRootMisfits.optimum_weighted_bounds supply demand base penalty x y cap hp hx hy

/-- Proposition 6: forced flow for one source type. Source-reviewed, uncompiled proof wrapper. -/
theorem one_source_objective (supply : Fin 1 → ℕ) (demand : J → ℕ)
    (cost x : Fin 1 → J → ℕ) (hx : Feasible supply demand x) :
    objective cost x = ∑ j, demand j * cost 0 j := by
  exact AllRootMisfits.one_source_objective supply demand cost x hx

end AllRootMisfitsChallenge
