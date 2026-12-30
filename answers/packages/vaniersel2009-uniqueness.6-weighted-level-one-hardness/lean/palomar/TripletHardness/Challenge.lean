module

public import TripletHardness.UnweightedDefs

@[expose] public section

/-! Palomar target signatures over the shared definitions. -/

namespace TripletHardnessChallenge
open TripletHardness TripletHardness.Taxon TripletHardness.Unweighted

/-- Lemma 2.2: local scaffold completion. -/
theorem four_scaffold_completion {A B C Z : Port}
    (h2 : portCompatible A B Z) (h4 : portCompatible A Z C)
    (h3 : portCompatible B Z A) (h7 : portCompatible C Z B) :
    portCompatible A B C ∧ portCompatible C Z A ∧ portCompatible B Z C := by
  sorry

/-- Lemma 2.3: two-guard interval. -/
theorem two_guard_interval (s : Bool) (i j : ℕ) (hij : i < j) (V : Port) :
    (portTriplet V (some (s,j)) (some (s,i)) ∧
      portTriplet (some (s,j)) none V) ↔
    ∃ k : ℕ, V = some (s,k) ∧ i < k ∧ k < j := by
  sorry

/-- Lemma 2.2: supporting gall. -/
theorem scaffold_gall {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ d : Fin N.height, ∃ s t : Bool, ∃ i j k : ℕ,
      Before N d a b ∧ Before N d a c ∧ Before N d a z ∧ s ≠ t ∧ i < j ∧
      N.address a d = some (s,i) ∧ N.address b d = some (s,j) ∧
      N.address c d = some (t,k) ∧ N.address z d = none := by
  sorry

/-- Lemma 3.2: unique first separator of a fixed pair. -/
theorem first_split_unique {ι : Type} (N : GallCode ι) {x y : ι}
    {d e : Fin N.height} (hd : Before N d x y)
    (hd' : N.address x d ≠ N.address y d) (he : Before N e x y)
    (he' : N.address x e ≠ N.address y e) : d = e := by
  sorry

/-- Lemma 3.1: distinct unordered-cherry observations. -/
theorem observation_injective {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    Function.Injective (observation A) := by
  sorry

/-- Lemma 3.1: exactly 9m proper distinct triplets. -/
theorem input_size_and_proper {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    (inputTriplets A).card = 9 * m ∧ ∀ t ∈ inputTriplets A, ProperTriplet t := by
  sorry

/-- Lemma 3.1: actual-set objective equals block sum. -/
theorem inputScore_eq {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) : inputScore A N = targetScore A N := by
  sorry

/-- Lemma 3.2: all good blocks synchronize. -/
theorem common_rank {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, ∀ e, BlockGood A N e →
      Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)) →
      r (A.tail e) < r (A.head e) := by
  sorry

/-- Lemma 3.3: injective loss-preserving repair. -/
theorem input_repair {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      inputScore A N ≤ 8 * (m : ℚ) + sourceScore A r := by
  sorry

/-- Lemma 3.4: exact canonical score. -/
theorem canonical_score {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r : Fin n → ℕ) : inputScore A (canonicalCode r) =
      8 * (m : ℚ) + sourceScore A r := by
  sorry

/-- Lemma 3.4: distinct canonical leaf addresses. -/
theorem canonical_injective {n m : ℕ} (r : Fin n → ℕ) :
    Function.Injective (canonicalCode (m := m) r).address := by
  sorry

/-- Theorem 1.1: strict-order optimum attainment. -/
theorem sourceOpt_attained_injective {n m : ℕ} (A : Arcs n m) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ sourceScore A r = sourceOpt A := by
  sorry

/-- Theorem 1.1: exact unweighted set optimum. -/
theorem exact_optimum {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    IsGreatest {q : ℚ | ∃ N : GallCode (Leaf n m), inputScore A N = q}
      (8 * (m : ℚ) + sourceOpt A) := by
  sorry

/-- Theorem 4.1: L-reduction constants (17,1). -/
theorem reduction_bounds {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) :
    8 * (m : ℚ) + sourceOpt A ≤ 17 * sourceOpt A ∧
    ∃ r : Fin n → ℕ, Function.Injective r ∧ sourceOpt A - sourceScore A r ≤
      (8 * (m : ℚ) + sourceOpt A) - inputScore A N := by
  sorry

/-- Theorem 4.1: relative approximation transfer. -/
theorem approximation_transfer {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - 17 * ε) * sourceOpt A ≤ sourceScore A r := by
  sorry

/-- Theorem 4.2: exact actual-set occurrence counts. -/
theorem occurrence_formulas {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    occurrences A .a = 5 * m ∧ occurrences A .c = 2 * m ∧
    (∀ v, occurrences A (.var v) = 3 * degree A v) ∧
    (∀ e, occurrences A (.b e) = 7 ∧ occurrences A (.z e) = 7) := by
  sorry

/-- Theorem 4.2: at most nine outside two anchors. -/
theorem bounded_occurrences {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (hdeg : ∀ v, degree A v ≤ 3) (x : Leaf n m) (ha : x ≠ .a) (hc : x ≠ .c) :
    occurrences A x ≤ 9 := by
  sorry

/-- Theorem 4.3: constructive 17/18 family guarantee. -/
theorem reduction_family_approximation {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    ∃ r : Fin n → ℕ, (17 / 18 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤
      inputScore A (canonicalCode r) := by
  sorry

theorem recover_private {n m : ℕ} (A : Arcs n m) (p q : Leaf n m) :
    (({.a, p}, q) ∈ inputTriplets A ∧ q ≠ .c) ↔
    ∃ e : Fin m, p = .b e ∧ q = .z e := by
  sorry

theorem recover_arc {n m : ℕ} (A : Arcs n m) (e : Fin m) (p q : Leaf n m) :
    (({.z e, p}, q) ∈ inputTriplets A ∧ p ≠ .a ∧ p ≠ .c ∧ p ≠ .b e) ↔
    p = .var (A.head e) ∧ q = .var (A.tail e) := by
  sorry

theorem oriented_transfer {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r₀ : Fin n → ℕ) (h₀ : 2 * (m : ℚ) ≤ 3 * sourceScore A r₀)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    (26 / 27 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A (canonicalCode r₀) ∧
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - 13 * ε) * sourceOpt A ≤ sourceScore A r := by
  sorry

theorem better_order {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r₀ : Fin n → ℕ) (hi : Function.Injective r₀)
    (h₀ : 2 * (m : ℚ) ≤ 3 * sourceScore A r₀)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - ε) * sourceOpt A ≤ (1 + 12 * ε) * sourceScore A r := by
  sorry

theorem degree_approximation {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r : Fin n → ℕ) (h : 11 * sourceOpt A ≤ 12 * sourceScore A r) :
    (107 / 108 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤
      inputScore A (canonicalCode r) := by
  sorry

end TripletHardnessChallenge
