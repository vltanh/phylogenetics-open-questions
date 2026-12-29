import BlockSeeds.Model

open BlockSeeds
open scoped BigOperators

namespace BlockSeedsChallenge

theorem glue_single {α : Type} {n : ℕ} (S : Words α n) (B D : Bag n)
    (A E : Alignment α n) (hB : LegalOn S B A) (hD : LegalOn S D E)
    (overlap : (B ∩ D).card ≤ 1) :
    ∃ G, LegalOn S (B ∪ D) G ∧ project B G = project B A ∧
      project D G = project D E := by
  sorry

theorem glue_forest {α : Type} {n m : ℕ} (S : Words α n) (bags : Fin m → Bag n)
    (localA : Fin m → Alignment α n)
    (order : AttachmentOrder (List.ofFn bags) ∅)
    (valid : ∀ b, LegalOn S (bags b) (localA b)) :
    ∃ A, Legal S A ∧ ∀ b, project (bags b) A = project (bags b) (localA b) := by
  sorry

theorem crossing_count {n : ℕ} (B D : Bag n) (disjoint : Disjoint B D) :
    (crossPairs B D).card = B.card * D.card := by
  sorry

theorem route_certificate {α : Type} {n m : ℕ} (d : Cost α)
    (hd : IsMetric d) (bags : Fin m → Bag n) (routes : Routes m n)
    (valid : ValidRoutes bags routes) (A : Alignment α n) :
    SP d A ≤ routedSP d bags (RouteWeights routes) A := by
  sorry

theorem routed_minimum {α : Type} {n m : ℕ} (S : Words α n) (d : Cost α)
    (hd : IsMetric d) (bags : Fin m → Bag n) (routes : Routes m n)
    (valid : ValidRoutes bags routes) (order : AttachmentOrder (List.ofFn bags) ∅)
    (localA : Fin m → Alignment α n)
    (opt : ∀ b, IsMin (LegalOn S (bags b))
      (weightedSP d (bags b) (RouteWeights routes b)) (localA b)) :
    ∃ A, IsMin (Legal S) (routedSP d bags (RouteWeights routes)) A ∧
      routedSP d bags (RouteWeights routes) A =
        ∑ b : Fin m, weightedSP d (bags b) (RouteWeights routes b) (localA b) ∧
      SP d A ≤ routedSP d bags (RouteWeights routes) A := by
  sorry

theorem shortcut_leg {α : Type} {n m : ℕ} (d : Cost α) (hd : IsMetric d)
    (A : Alignment α n) (p : Pair n) (legs : List (Leg m n))
    (walk : Walk p.1.1 legs p.1.2) :
    legCost d A p ≤ (legs.map fun leg => legCost d A leg.2).sum := by
  sorry

theorem best_path_partition (U : ℕ → ℕ → ℚ) (r b : ℕ) (hr : 2 ≤ r) :
    (∃ part ∈ Partitions r b, pathDP U r b = IntervalCost U part) ∧
      ∀ part ∈ Partitions r b, pathDP U r b ≤ IntervalCost U part := by
  sorry

theorem noninteracting_constant {α : Type} {n : ℕ} (S : Words α n) (d : Cost α)
    (hd : IsMetric d) (A : Alignment α n) (valid : Legal S A) (p : Pair n)
    (noInteraction : ¬ Interacts d S p) :
    legCost d A p = gapBaseline d S p := by
  sorry

theorem interaction_optimum {α : Type} {n m : ℕ} (S : Words α n) (d : Cost α)
    (hd : IsMetric d) (bags : Fin m → Bag n)
    (order : AttachmentOrder (List.ofFn bags) ∅)
    (edges : ∀ p, Interacts d S p → ∃ b, p ∈ PairsIn (bags b))
    (unique : ∀ p b c, p ∈ PairsIn (bags b) → p ∈ PairsIn (bags c) → b = c)
    (localA : Fin m → Alignment α n)
    (opt : ∀ b, IsMin (LegalOn S (bags b))
      (weightedSP d (bags b) (fun _ => 1)) (localA b)) :
    ∃ A, IsMin (Legal S) (SP d) A ∧
      ∀ b, project (bags b) A = project (bags b) (localA b) := by
  sorry

theorem witness_optimum (h : ℕ) (bound : 6 ≤ h) :
    (∃ A, Legal (witnessWords h) A ∧ SP indelMetric A = 72 + 120 * (h : ℚ)) ∧
      ∀ A, Legal (witnessWords h) A → 72 + 120 * (h : ℚ) ≤ SP indelMetric A := by
  sorry

theorem witness_bag_seed (h : ℕ) (bound : 6 ≤ h) (A : Alignment WitnessLetter 7)
    (opt : IsMin (Legal (witnessWords h))
      (routedSP indelMetric witnessBags witnessWeight) A) :
    SP indelMetric A = 72 + 120 * (h : ℚ) := by
  sorry

theorem witness_star_bound (h : ℕ) (bound : 6 ≤ h) :
    (∀ c A, Legal (witnessWords h) A →
      SpokeOptimal (witnessWords h) indelMetric A c →
      72 + 120 * (h : ℚ) + 2 * ((h : ℚ) - 1) ≤ SP indelMetric A) ∧
      ∃ c A, Legal (witnessWords h) A ∧ SpokeOptimal (witnessWords h) indelMetric A c ∧
        SP indelMetric A = 72 + 120 * (h : ℚ) + 2 * ((h : ℚ) - 1) := by
  sorry

theorem retains_seed_pool {α : Type} {n : ℕ} (d : Cost α) (S : Words α n)
    (seeds visited : List (Alignment α n)) (seed : Alignment α n)
    (mem : seed ∈ seeds) (best : ∀ A ∈ seeds, SP d seed ≤ SP d A)
    (legalSeeds : ∀ A ∈ seeds, Legal S A) (legalVisited : ∀ A ∈ visited, Legal S A) :
    Legal S (retain d seed visited) ∧
      (∀ A ∈ seeds, SP d (retain d seed visited) ≤ SP d A) ∧
      (∀ A ∈ visited, SP d (retain d seed visited) ≤ SP d A) := by
  sorry

end BlockSeedsChallenge
