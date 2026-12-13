import ShapeDominance.Main

namespace ShapeDominanceChallenge

open ShapeDominance

set_option autoImplicit false

theorem mergeState {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    («prefix» suffix : Path) (i j : ℕ) (valid : validPath «prefix» i j) :
    suffixCost A B c (fun _ => .both) 0 0 («prefix» ++ suffix) =
      prefixCost A B c «prefix» + suffixCost A B c (finalShape A B «prefix») i j suffix := by
  exact ShapeDominance.mergeState A B c «prefix» suffix i j valid

theorem firstEventExcess {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j : ℕ) (w : Path) :
    suffixCost A B c u i j w - suffixCost A B c v i j w
      = firstExcess A B c u v i j w := by
  exact ShapeDominance.firstEventExcess A B c u v i j w

theorem compressedExcess {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j m n : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    let g := compress A B c u v i j m n
    ∀ z : ℝ,
      (∃ w : Path, validPath w (m - i) (n - j) ∧
        z = suffixCost A B c u i j w - suffixCost A B c v i j w) ↔
      (∃ w : Path, validPath w g.a g.b ∧ z = g.terminal + g.pathWeight 0 0 w) := by
  exact ShapeDominance.compressedExcess A B c u v i j m n hi hj

theorem gridMaximum (g : Grid) (x y : ℕ) :
    IsGreatest {z : ℝ | ∃ w : Path, validPath w x y ∧ z = g.pathWeight 0 0 w}
      (g.best x y) := by
  exact ShapeDominance.gridMaximum g x y

theorem dominatesIff {r s : ℕ} (A : Profile r) (B : Profile s) (c : Costs r s)
    (u v : Shape r s) (i j m n : ℕ) (hi : i ≤ m) (hj : j ≤ n) (P Q : ℝ) :
    let g := compress A B c u v i j m n
    P + (g.terminal + g.best g.a g.b) ≤ Q ↔
      ∀ w : Path, validPath w (m - i) (n - j) →
        P + suffixCost A B c u i j w ≤ Q + suffixCost A B c v i j w := by
  exact ShapeDominance.dominatesIff A B c u v i j m n hi hj P Q

theorem strictWitness (q : ℕ) (hq : 0 < q) (g h : ℝ) (hg : 0 < g) (hh : 0 < h) :
    let A := witnessProfile q
    let c := uniformGapCosts (q + q) (q + q) g h
    let u := finalShape A A witnessS
    let v := finalShape A A witnessT
    let grid := compress A A c u v 2 2 3 3
    validPath witnessS 2 2 ∧ validPath witnessT 2 2 ∧
    prefixCost A A c witnessS = prefixCost A A c witnessT ∧
    (∀ w : Path, validPath w 2 2 → finalShape A A w = u →
      prefixCost A A c witnessS ≤ prefixCost A A c w) ∧
    (∀ w : Path, validPath w 2 2 → finalShape A A w = v →
      prefixCost A A c witnessT ≤ prefixCost A A c w) ∧
    (differing u v).length = 2 * q ^ 2 ∧ grid.a = 1 ∧ grid.b = 1 ∧
    grid.terminal + grid.best grid.a grid.b = 0 ∧
    grid.independentBound = 2 * (q : ℝ)^2 * (g + h) := by
  exact ShapeDominance.strictWitness q hq g h hg hh

end ShapeDominanceChallenge
