import BlockParsimony.Counting
import Mathlib.Tactic.Ring

namespace BlockParsimony
open scoped BigOperators
variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]

/-- A nonempty set of natural-number costs attains its minimum, even if the
state alphabet itself is infinite. -/
theorem minimum_attained {A : Type*} [Nonempty A] (f : A → ℕ) :
    ∃ a, f a = minimum f := by
  classical
  unfold minimum
  exact Nat.find_spec (p := fun n => ∃ a : A, f a = n) _

theorem minimum_le {A : Type*} [Nonempty A] (f : A → ℕ) (a : A) :
    minimum f ≤ f a := by
  classical
  unfold minimum
  exact Nat.find_min' _ ⟨a, rfl⟩

theorem le_minimum {A : Type*} [Nonempty A] (f : A → ℕ) (n : ℕ)
    (h : ∀ a, n ≤ f a) : n ≤ minimum f := by
  obtain ⟨a, ha⟩ := minimum_attained f
  simpa [ha] using h a

theorem parsimony_attained (N : Incidence V E) (S : Finset E)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] :
    ∃ x : Colorings allowed, score N S x.val = parsimony N S allowed :=
  minimum_attained _

theorem parsimony_le (N : Incidence V E) (S : Finset E)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (x : Colorings allowed) :
    parsimony N S allowed ≤ score N S x.val := minimum_le _ x

/-- Minimize after transferring the same feasible coloring.  The allowed-state
sets can encode fully known characters, wildcards, or ambiguity sets. -/
theorem parsimony_ratio [Fintype B] (N : Incidence V E) (S T : Finset E)
    (label : E → B) (hspan : Spans N S) (hcycle : CycleRespecting N label)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ k) :
    parsimony N T allowed ≤ (k + 1) * parsimony N S allowed := by
  obtain ⟨x, hx⟩ := parsimony_attained N S allowed
  calc
    parsimony N T allowed ≤ score N T x.val := parsimony_le N T allowed x
    _ ≤ (k + 1) * score N S x.val := coloring_ratio hspan hcycle x.val k hbudget
    _ = (k + 1) * parsimony N S allowed := by rw [hx]

/-- The network minimum is no greater than the score of a particular member. -/
theorem soft_le_parsimony (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : T ∈ family)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] :
    softScore N family allowed ≤ parsimony N T allowed := by
  obtain ⟨x, hx⟩ := parsimony_attained N T allowed
  calc
    softScore N family allowed ≤ score N T x.val :=
      minimum_le (fun z : Members family × Colorings allowed => score N z.1.val z.2.val)
        (⟨T, hT⟩, x)
    _ = parsimony N T allowed := hx

/-- A fixed target is an approximation for the entire family of spanning
subgraphs.  The budget is an edge count, not a score hypothesis. -/
theorem soft_ratio [Fintype B] (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (label : E → B)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  obtain ⟨⟨S, x⟩, hx⟩ := minimum_attained
    (fun z : Members family × Colorings allowed => score N z.1.val z.2.val)
  calc
    parsimony N T allowed ≤ score N T x.val := parsimony_le N T allowed x
    _ ≤ (k + 1) * score N S.val x.val :=
      coloring_ratio (hspan S.val S.property) hcycle x.val k (hbudget S.val S.property)
    _ = (k + 1) * softScore N family allowed := by rw [hx]; rfl

/-- Explicit lower and upper approximation certificate, including zero scores. -/
theorem soft_interval [Fintype B] (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : T ∈ family) (label : E → B)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    softScore N family allowed ≤ parsimony N T allowed ∧
      parsimony N T allowed ≤ (k + 1) * softScore N family allowed :=
  ⟨soft_le_parsimony N family T hT allowed,
   soft_ratio N family T label hspan hcycle allowed k hbudget⟩

/-- Nonnegative integral site weights do not alter the factor. -/
theorem alignment_ratio {I : Type*} [Fintype I] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    alignmentScore N T allowed weight ≤
      (k + 1) * independentScore N family allowed weight := by
  unfold alignmentScore independentScore
  calc
    (∑ i, weight i * parsimony N T (allowed i)) ≤
        ∑ i, weight i * ((k + 1) * softScore N family (allowed i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.mul_le_mul_left (weight i)
        (soft_ratio N family T label hspan hcycle (allowed i) k hbudget)
    _ = (k + 1) * ∑ i, weight i * softScore N family (allowed i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Allowing a separate tree at every site cannot increase the minimum. -/
theorem independent_le_common {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (allowed : I → V → Set C) [∀ i, Nonempty (Colorings (allowed i))]
    (weight : I → ℕ) :
    independentScore N family allowed weight ≤ commonScore N family allowed weight := by
  apply le_minimum
  intro S
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left (weight i)
    (soft_le_parsimony N family S.val S.property (allowed i))

/-- The same target approximates the common-tree objective as well. -/
theorem common_alignment_ratio {I : Type*} [Fintype I] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    alignmentScore N T allowed weight ≤ (k + 1) * commonScore N family allowed weight :=
  (alignment_ratio N family T label hspan hcycle allowed weight k hbudget).trans
    (Nat.mul_le_mul_left (k + 1) (independent_le_common N family allowed weight))

end BlockParsimony
