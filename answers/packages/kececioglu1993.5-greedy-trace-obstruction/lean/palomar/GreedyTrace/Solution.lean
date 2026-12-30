module

public import GreedyTrace

@[expose] public section
namespace GreedyTraceClaims

open Finset GreedyTrace

section

theorem bounded_matching_weights {n i : ℕ} (hi : i < n) :
    (n : ℤ) ≤ matchWeight n i ∧ matchWeight n i ≤ 4 * (n : ℤ) := by
  exact GreedyTrace.bounded_matching_weights hi

theorem interval_balanced (k r : ℕ) :
    (early (Ico k (k + r))).card ≤ (late (Ico k (k + r))).card + 1 ∧
    (late (Ico k (k + r))).card ≤ (early (Ico k (k + r))).card + 1 := by
  exact GreedyTrace.interval_balanced k r

theorem frontier_centre {n k : ℕ} (hk : k + 5 ≤ n) (right : Bool) :
    hasCentre right (Ico k n) ∧ hasCentre right (side right (Ico k n)) := by
  exact GreedyTrace.frontier_centre hk right

theorem greedy_exists (n : ℕ) (s : State) (hy : s.nextY ≤ 2) :
    ∃ q : ℤ, GreedyRun n s q := by
  exact GreedyTrace.greedy_exists n s hy

theorem initial_greedy_exists (n : ℕ) : ∃ q : ℤ, GreedyRun n (initial n) q := by
  exact GreedyTrace.initial_greedy_exists n

theorem rectangle_cut_bound (p q s t : ℤ)
    (hp : 5 ≤ p) (hq : 5 ≤ q) (hpq : p ≤ q + 1) (hqp : q ≤ p + 1)
    (hs : 0 ≤ s) (hsp : s ≤ p) (ht : 0 ≤ t) (htq : t ≤ q) :
    p + q + 3 < (s + t) * (p + q - s - t) + 3 * (p - s + t) := by
  exact GreedyTrace.rectangle_cut_bound p q s t hp hq hpq hqp hs hsp ht htq

theorem no_y_cut_bound (r c : ℤ) (hc : 2 ≤ c) (hcr : c ≤ r) :
    r + 3 < c * (r - c) + 3 * c := by
  exact GreedyTrace.no_y_cut_bound r c hc hcr

theorem unique_minimum {n k : ℕ} {R : Finset ℕ} (hn : 0 < n)
    (hk : k ∈ R) (hmin : ∀ i ∈ R, k ≤ i) (hmax : ∀ i ∈ R, i < n)
    (hp : 5 ≤ (early R).card) (hq : 5 ≤ (late R).card)
    (hpq : (early R).card ≤ (late R).card + 1)
    (hqp : (late R).card ≤ (early R).card + 1) :
    ∀ c, Valid ⟨R, 0⟩ c → c ≠ singletonColumn k →
      loss n ⟨R, 0⟩ (singletonColumn k) < loss n ⟨R, 0⟩ c := by
  exact GreedyTrace.unique_minimum hn hk hmin hmax hp hq hpq hqp

theorem minimum_iff_singleton {n k : ℕ} {R : Finset ℕ} (hn : 0 < n)
    (hk : k ∈ R) (hmin : ∀ i ∈ R, k ≤ i) (hmax : ∀ i ∈ R, i < n)
    (hp : 5 ≤ (early R).card) (hq : 5 ≤ (late R).card)
    (hpq : (early R).card ≤ (late R).card + 1)
    (hqp : (late R).card ≤ (early R).card + 1) (c : Column) :
    Minimum n ⟨R, 0⟩ c ↔ c = singletonColumn k := by
  exact GreedyTrace.minimum_iff_singleton hn hk hmin hmax hp hq hpq hqp c

theorem suffix_minimum {n k : ℕ} (hk : k + 10 ≤ n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = singletonColumn k := by
  exact GreedyTrace.suffix_minimum hk c

theorem run_le_budget {n : ℕ} {s : State} {q : ℤ} (hr : Run n s q) :
    q ≤ budget n s.remaining := by
  exact GreedyTrace.run_le_budget hr

theorem small_tail_bound {n : ℕ} {s : State} {q : ℤ}
    (hcard : s.remaining.card ≤ 9) (hindices : ∀ i ∈ s.remaining, i < n)
    (hrun : Run n s q) : q ≤ 72 * (n : ℤ) := by
  exact GreedyTrace.small_tail_bound hcard hindices hrun

theorem controlled_bound {n : ℕ} {q : ℤ} (h : ControlledRun n (initial n) q) :
    q ≤ 72 * (n : ℤ) := by
  exact GreedyTrace.controlled_bound h

theorem clique_alignment_lower (n : ℕ) :
    cliqueLowerBound n ≤ alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.clique_alignment_lower n

theorem quantitative_obstruction (n : ℕ) (hn : 10 ≤ n) :
    (∃ q : ℤ, GreedyRun n (initial n) q) ∧
    (∀ q : ℤ, ControlledRun n (initial n) q → q ≤ 72 * (n : ℤ)) ∧
    cliqueLowerBound n ≤ alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.quantitative_obstruction n hn

theorem ratio_certificate {n : ℕ} {q : ℤ}
    (hrun : ControlledRun n (initial n) q) :
    q * (n.choose 2 : ℤ) ≤ 72 * alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.ratio_certificate hrun

theorem no_constant_factor (K : ℕ) :
    ∃ n : ℕ, 10 ≤ n ∧ (∃ q : ℤ, GreedyRun n (initial n) q) ∧
      ∀ q : ℤ, ControlledRun n (initial n) q →
        (K : ℤ) * q < alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.no_constant_factor K

theorem mismatch_bound {R C : Finset ℕ} (h : C ⊆ R) :
    min (early R).card (late R).card ≤
      min C.card (R.card - C.card) + ((early R \ C) ∪ late C).card := by
  exact GreedyTrace.mismatch_bound h

theorem loss_lower {R C : Finset ℕ} {n : ℕ} {b : ℤ} (hC : C ⊆ R) (hb : 0 ≤ b)
    (hs : b ≤ (n : ℤ) * (max C.card (R.card - C.card) : ℕ))
    (hm : ∀ i ∈ R, b ≤ matchWeight n i) :
    b * (min (early R).card (late R).card : ℕ) ≤ loss n ⟨R, 0⟩ ⟨C, true⟩ := by
  exact GreedyTrace.loss_lower hC hb hs hm

theorem suffix_threshold {n k : ℕ} (hk : k + 6 ≤ n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = singletonColumn k := by
  exact GreedyTrace.suffix_threshold hk c

theorem five_cost {n k : ℕ} (hk : k + 5 = n) :
    loss n (suffix n k) ⟨early (Ico k n), true⟩ = 6 * (n : ℤ) := by
  exact GreedyTrace.five_cost hk

theorem five_minimum {n k : ℕ} (hk : k + 5 = n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = ⟨early (Ico k n), true⟩ := by
  exact GreedyTrace.five_minimum hk c

theorem end_threshold {n k : ℕ} (hk : k + 6 ≤ n) (right : Bool) (c : Column) :
    EndMinimum n (Ico k n) right c ↔ c = singletonColumn k := by
  exact GreedyTrace.end_threshold hk right c

theorem end_split {n k : ℕ} (hk : k + 5 = n) (right : Bool) (c : Column) :
    EndMinimum n (Ico k n) right c ↔ c = ⟨side right (Ico k n), true⟩ := by
  exact GreedyTrace.end_split hk right c

theorem last_whole {n : ℕ} {R : Finset ℕ} {right : Bool} {c : Column}
    (hr : side right R = R) (hm : LastMinimum n R right c) : c = ⟨R, true⟩ := by
  exact GreedyTrace.last_whole hr hm

theorem greedy_to_ends {n : ℕ} {s : State} {q : ℤ} (h : GreedyRun n s q) :
    (s.nextY = 0 → EndRun n s.remaining q) ∧
    (s.nextY = 1 → LastRun n true s.remaining q) := by
  exact GreedyTrace.greedy_to_ends h

theorem split_value {n k : ℕ} (hk : k + 5 = n) (right : Bool) :
    jointValue n right (side right (Ico k n)) +
      jointValue n (!right) (side (!right) (Ico k n)) = 24 * (n : ℤ) - 10 := by
  exact GreedyTrace.split_value hk right

theorem endpoints_score {n : ℕ} {R : Finset ℕ} {q : ℤ} (h : EndRun n R q) :
    ∀ k, k + 5 ≤ n → R = Ico k n → q = 24 * (n : ℤ) - 10 := by
  exact GreedyTrace.endpoints_score h

theorem exact_greedy {n : ℕ} (hn : 5 ≤ n) (q : ℤ) :
    GreedyRun n (initial n) q ↔ q = 24 * (n : ℤ) - 10 := by
  exact GreedyTrace.exact_greedy hn q

theorem witness_score {n : ℕ} (hn : 5 ≤ n) :
    alignmentScore (greedyAlignment n) = 24 * (n : ℤ) - 10 := by
  exact GreedyTrace.witness_score hn

theorem partition_bound {n : ℕ} {R C : Finset ℕ} (h : C ⊆ R)
    (hR : ∀ i ∈ R, i < n) (hr : 7 ≤ R.card) :
    jointValue n false C + jointValue n true (R \ C) ≤ bestJoint n R := by
  exact GreedyTrace.partition_bound h hR hr

theorem run_optimum_bound {n : ℕ} {R : Finset ℕ} {q : ℤ} (hR : ∀ i ∈ R, i < n)
    (hr : 7 ≤ R.card) (h : Run n ⟨R, 0⟩ q) : q ≤ bestJoint n R := by
  exact GreedyTrace.run_optimum_bound hR hr h

theorem best_suffix {n k : ℕ} (h : k ≤ n) :
    bestJoint n (Ico k n) = bestValue n (n-k) := by
  exact GreedyTrace.best_suffix h

theorem exact_continuation {n : ℕ} (hn : 9 ≤ n) :
    ControlledRun n (initial n) (56 * (n : ℤ) - 20) ∧
    ∀ q, ControlledRun n (initial n) q → q ≤ 56 * (n : ℤ) - 20 := by
  exact GreedyTrace.exact_continuation hn

theorem alignment_bound {n : ℕ} (hn : 7 ≤ n) (a : Alignment n) :
    alignmentScore a ≤ bestValue n n := by
  exact GreedyTrace.alignment_bound hn a

theorem alignment_optimum {n : ℕ} (hn : 7 ≤ n) :
    max (alignmentScore (cliqueAlignment n)) (alignmentScore (oppositeAlignment n)) =
      bestValue n n ∧
    ∀ a : Alignment n, alignmentScore a ≤ bestValue n n := by
  exact GreedyTrace.alignment_optimum hn

theorem no_endpoint_factor (K : ℕ) :
    ∃ n : ℕ, 10 ≤ n ∧ (∃ q, EndRun n (Ico 0 n) q) ∧
      ∀ q, EndRun n (Ico 0 n) q → (K : ℤ) * q < bestValue n n := by
  exact GreedyTrace.no_endpoint_factor K

end

end GreedyTraceClaims
