import Mathlib

open scoped BigOperators
open Filter

namespace ClusterCuts

noncomputable def cutWeight {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (group side : Finset V) : ℝ :=
  ∑ u ∈ side, ∑ v ∈ group \ side, w u v

noncomputable def ProperSide {V : Type*} (S A : Finset V) : Prop :=
  A.Nonempty ∧ A ⊂ S

noncomputable def Robust {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (k : ℝ) (S : Finset V) : Prop :=
  ∀ A, ProperSide S A → k < cutWeight w S A

noncomputable def maximalRobust {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (k : ℝ) (S A : Finset V) : Prop :=
  A.Nonempty ∧ A ⊆ S ∧ Robust w k A ∧
    ∀ U, A ⊂ U → U ⊆ S → ¬ Robust w k U

inductive RefinesByMinCut {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (threshold : ℕ → ℝ) : Finset V → Finset (Finset V) → Prop
  | stop (S : Finset V) (h : Robust w (threshold S.card) S) :
      RefinesByMinCut w threshold S {S}
  | split (S A : Finset V) (L R : Finset (Finset V)) (side : ProperSide S A)
      (cheap : cutWeight w S A ≤ threshold S.card)
      (minimal : ∀ B, ProperSide S B → cutWeight w S A ≤ cutWeight w S B)
      (left : RefinesByMinCut w threshold A L)
      (right : RefinesByMinCut w threshold (S \ A) R) :
      RefinesByMinCut w threshold S (L ∪ R)

noncomputable def edgeUniverse {V : Type*} [DecidableEq V] [Fintype V]
    (before : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => before e.1 e.2

noncomputable def independentEdgeProbability {V : Type*} [DecidableEq V]
    (edges : Finset (V × V)) (chance : V → V → ℝ)
    (event : Finset (V × V) → Prop) : ℝ := by
  classical
  exact ∑ G ∈ edges.powerset.filter event,
    (∏ e ∈ G, chance e.1 e.2) * (∏ e ∈ edges \ G, (1 - chance e.1 e.2))

noncomputable def weightGraph {V : Type*} [DecidableEq V] (G : Finset (V × V))
    (u v : V) : ℝ :=
  if (u, v) ∈ G ∨ (v, u) ∈ G then 1 else 0

noncomputable def erProbability (m : ℕ) (a k : ℝ) : ℝ :=
  independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·))
    (fun _ _ => a * Real.log (m : ℝ) / m)
    (fun G => Robust (weightGraph G) k Finset.univ)

noncomputable def degreeRate (c a : ℝ) : ℝ :=
  a - c + c * Real.log (c / a)

noncomputable def blockLex {K m : ℕ} (u v : Fin K × Fin m) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

noncomputable def plantedPartition (K m : ℕ) : Finset (Finset (Fin K × Fin m)) := by
  classical
  exact Finset.univ.image fun i : Fin K => Finset.univ.filter fun x => x.1 = i

noncomputable def blockProbability {K : ℕ} (m : ℕ)
    (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ) (threshold : ℕ → ℝ) : ℝ :=
  independentEdgeProbability (edgeUniverse (blockLex (K := K) (m := m)))
    (fun u v => if u.1 = v.1 then a u.1 * Real.log (m : ℝ) / m
      else b u.1 v.1 * Real.log (m : ℝ) / (m : ℝ)^2)
    (fun G => RefinesByMinCut (weightGraph G) threshold Finset.univ
      (plantedPartition K m))

noncomputable def quotientEligible {K : ℕ} (b : Fin K → Fin K → ℝ) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin K), 2 ≤ S.card → ∃ A, ProperSide S A ∧ cutWeight b S A < c

noncomputable def ariNumerator (N T P X : ℝ) : ℝ := X - T * P / N
noncomputable def ariDenominator (N T P : ℝ) : ℝ := (T + P) / 2 - T * P / N
noncomputable def ari (N T P X : ℝ) : ℝ := ariNumerator N T P X / ariDenominator N T P


/-- Any eligible cut may be used at an internal node. -/
inductive RefinesByCut {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (k : ℝ) : Finset V → Finset (Finset V) → Prop
  | stop (S : Finset V) (h : Robust w k S) : RefinesByCut w k S {S}
  | split (S A : Finset V) (L R : Finset (Finset V)) (side : ProperSide S A)
      (cheap : cutWeight w S A ≤ k)
      (left : RefinesByCut w k A L) (right : RefinesByCut w k (S \ A) R) :
      RefinesByCut w k S (L ∪ R)

end ClusterCuts
