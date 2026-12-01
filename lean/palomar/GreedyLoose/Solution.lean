module
public import GreedyLoose.Results
public noncomputable section

namespace GreedyLooseChallenge
open GreedyLoose Filter

theorem obstruction_card {X : Finset ℕ} {C : Profile} (h : valid X C) {e : System}
    (he : e ∈ edges X C) : e.card = 2 ∨ e.card = 3 := by
  exact GreedyLoose.obstruction_card h he

theorem obstruction_test {X : Finset ℕ} {C : Profile} (h : valid X C) {A : System}
    (ha : A ⊆ vertices X C) : feasible X A ↔ independent (edges X C) A := by
  exact GreedyLoose.obstruction_test h ha

theorem universal_loose {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (loose X C) ∧ ∀ p ∈ pool C,
      (p ∈ loose X C ↔ ∀ A, maximalSystem X C A → p ∈ A) := by
  exact GreedyLoose.universal_loose h

theorem default_protection {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (defaultSeed C) ∧ defaultSeed C ⊆ pool C := by
  exact GreedyLoose.default_protection h

theorem greedy_optimal {X : Finset ℕ} {C : Profile} (h : valid X C) (seed : System)
    (hs : compatible X seed) (hp : seed ⊆ pool C) (order : List Feature)
    (ho : order.Nodup ∧ order.toFinset = vertices X C) :
    extension X C seed (greedy X C seed order) ∧
    ∀ T, extension X C seed T → lexAtLeast order (greedy X C seed order) T := by
  exact GreedyLoose.greedy_optimal h seed hs hp order ho

theorem bounded_loss {X : Finset ℕ} {C : Profile} (h : valid X C) (w : Feature → ℕ)
    (hw : ∀ p ∈ vertices X C, 0 < w p) (b : ℕ) :
    (∀ A ∈ search X C w b b ∅, extension X C (base X) A ∧ omitted C w A ≤ b) ∧
    ((search X C w b b ∅).Nonempty ↔ ∃ A, extension X C (base X) A ∧ omitted C w A ≤ b) := by
  exact GreedyLoose.bounded_loss h w hw b

theorem three_tree_reduction (N : ℕ) (E : GraphEdges) (h : original N E) (threshold : ℕ) :
    valid (hardTaxa N E) (hardRows N E) ∧ (hardRows N E).length = 3 ∧
    (∀ p ∈ vertices (hardTaxa N E) (hardRows N E), p.2 = ∅ ∧ support (hardRows N E) p = 1) ∧
    ((∃ S ⊆ Finset.range N, graphIndependent E S ∧ threshold ≤ S.card) ↔
      ∃ A, extension (hardTaxa N E) (hardRows N E) (base (hardTaxa N E)) A ∧
        E.length+threshold ≤ (A \ base (hardTaxa N E)).card) := by
  exact GreedyLoose.three_tree_reduction N E h threshold

end GreedyLooseChallenge
