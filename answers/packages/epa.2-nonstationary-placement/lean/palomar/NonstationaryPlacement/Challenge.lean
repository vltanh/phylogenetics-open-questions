import NonstationaryPlacement.Defs

open scoped BigOperators Matrix
open NonstationaryPlacement
namespace NonstationaryPlacementChallenge

theorem unit_det_range {k : ℕ} (hk : 2 ≤ k) (A : Table k) (hA : UnitTable A) :
    0 ≤ scaledDet A ∧ scaledDet A ≤ 1 := by sorry

theorem unit_det_lipschitz {k : ℕ} (hk : 2 ≤ k) (A B : Table k)
    (hA : UnitTable A) (hB : UnitTable B) :
    |scaledDet A - scaledDet B| ≤ detLip k * l1 (A - B) := by sorry

theorem path_product {k : ℕ} (p q r : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (A B : Table k) :
    normDet (A * inverseMarginal q * B) p r = normDet A p q * normDet B q r := by sorry

theorem quartet_scores (a b c d internal factor : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hi : 0 < internal) (hlt : internal < 1) (hf : 0 < factor) :
    factor * (a * internal * c) * (b * internal * d) =
      (factor * (a * b) * (c * d)) * internal^2 ∧
    factor * (a * internal * d) * (b * internal * c) =
      (factor * (a * b) * (c * d)) * internal^2 ∧
    (factor * (a * b) * (c * d)) * internal^2 < factor * (a * b) * (c * d) := by sorry

theorem product_interval (a b x y radius : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hax : |a - x| ≤ radius) (hby : |b - y| ≤ radius) :
    let I := (detInterval x radius).product (detInterval y radius)
    I.Contains (a * b) ∧ a * b - I.lower ≤ 4 * radius ∧ I.upper - a * b ≤ 4 * radius := by sorry

theorem descent_preserves {E N : Type*} [DecidableEq E] (tree : Index E N)
    (I : N → Fin 3 → Interval) (score : N → Fin 3 → ℝ) (pick : N → Option (Fin 3))
    (target : E) (root : N) (fuel : ℕ) (hin : target ∈ tree.candidates root)
    (hpick : ∀ n i, pick n = some i → Certified tree I n i)
    (htrue : ∀ n i m, target ∈ tree.candidates n → tree.child n i = some m →
      target ∈ tree.candidates m → ∀ j, (tree.child n j).isSome → score n j ≤ score n i)
    (hscores : ∀ n j, target ∈ tree.candidates n → (tree.child n j).isSome →
      (I n j).Contains (score n j)) :
    target ∈ tree.candidates (descend tree pick fuel root) := by sorry

theorem both_edge_coverage {X : Type*} [Fintype X] [DecidableEq X]
    (p q : Law X) (includesFirst includesSecond : Finset X) (α δ : ℝ)
    (hαp : 1 - α ≤ p.event includesFirst) (hαq : 1 - α ≤ q.event includesSecond)
    (htv : lawTV p q ≤ δ) :
    1 - 2 * α - δ ≤ p.event (includesFirst ∩ includesSecond) ∧
    1 - 2 * α - δ ≤ q.event (includesFirst ∩ includesSecond) := by sorry

theorem forced_call_lower_bound {X : Type*} [Fintype X] [DecidableEq X]
    (p q : Law X) (choosesFirst choosesSecond : Finset X) (δ : ℝ)
    (hdisjoint : Disjoint choosesFirst choosesSecond) (htv : lawTV p q ≤ δ) :
    (1 - δ) / 2 ≤ max (1 - p.event choosesFirst) (1 - q.event choosesSecond) := by sorry

end NonstationaryPlacementChallenge
