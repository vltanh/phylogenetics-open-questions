import SegmentSkeletons.Model

open scoped BigOperators
open Finset

namespace SegmentSkeletons

theorem region_is_finest {n k : ℕ} (I : Instance n k) (K : Alignment n) (ordered : Bool)
    (R : Column n → ℕ)
    (orders : ∀ X Y, baseArc I K ordered X Y → R X ≤ R Y)
    (keeps : ∀ u v, I.length u = 1 → I.length v = 1 →
      individuallyFeasible I K ordered u v → R {u} = R {v})
    (X Y : Column n)
    (there : Relation.TransGen (couplingArc I K ordered) X Y)
    (back : Relation.TransGen (couplingArc I K ordered) Y X) :
    R X = R Y := by
  sorry

theorem exhaustive_branch {n k : ℕ} (I : Instance n k)
    (F W : Finset (Pair n)) (_fresh : Disjoint F W)
    (exclusion : ∀ A, feasible I Finset.univ F A → ∃ e ∈ W, e ∉ usedPairs A) :
    optimum I Finset.univ F = W.sup (fun e => optimum I Finset.univ (insert e F)) := by
  sorry

theorem cycle_rank_obstruction {n m : ℕ} (arrival departure : Fin m → Segment n)
    (positive : 0 < m) (rank : Segment n → ℕ)
    (forward : ∀ i, rank (departure i) < rank (arrival (cyclicNext i))) :
    ∃ i, arrival i ≠ departure i ∧ rank (arrival i) ≠ rank (departure i) := by
  sorry

theorem sum_of_class_optima_bound {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (F : Finset (Pair n)) :
    optimum I univ F ≤ classBound I F := by
  sorry

theorem singleton_column_count {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (uniform : I.reward = uniformReward I)
    (F : Finset (Pair n)) (S : Alignment n) (hS : feasible I (short I) F S) :
    score I S = ((short I).card : ℤ) - S.length := by
  sorry

theorem compatible_class_optima_exact {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (F : Finset (Pair n)) (L S A : Alignment n)
    (_legalL : feasible I (long I) F L) (_legalS : feasible I (short I) F S)
    (legalA : feasible I univ F A) (sameColumns : A.Perm (L ++ S))
    (maxL : (score I L : Value) = optimum I (long I) F)
    (maxS : (score I S : Value) = optimum I (short I) F) :
    (score I A : Value) = optimum I univ F ∧ optimum I univ F = classBound I F := by
  sorry

theorem region_optimum_from_projections {ι G : Type*} [Fintype ι] {L : ι → Type*}
    (global : Finset G) (localChoices : (i : ι) → Finset (L i))
    (globalScore : G → ℤ) (localScore : (i : ι) → L i → ℤ)
    (localNonempty : ∀ i, (localChoices i).Nonempty)
    (restrict : ∀ g ∈ global, ∃ x : (i : ι) → L i,
      (∀ i, x i ∈ localChoices i) ∧ globalScore g = ∑ i, localScore i (x i))
    (concatenate : ∀ x : (i : ι) → L i, (∀ i, x i ∈ localChoices i) →
      ∃ g ∈ global, globalScore g = ∑ i, localScore i (x i)) :
    ∃ g ∈ global, (∀ other ∈ global, globalScore other ≤ globalScore g) ∧
      ∃ best : (i : ι) → L i,
        (∀ i, best i ∈ localChoices i ∧
          ∀ choice ∈ localChoices i, localScore i choice ≤ localScore i (best i)) ∧
        globalScore g = ∑ i, localScore i (best i) := by
  sorry

theorem vertex_cover_supersequence {n : ℕ} (E : Finset (Pair n))
    (simple : ∀ e ∈ E, e.1 < e.2) (t : ℕ) :
    (∃ w : List (Segment n), supersequence E w ∧ w.length ≤ n + t) ↔
      ∃ C : Column n, cover E C ∧ C.card ≤ t := by
  sorry

end SegmentSkeletons
