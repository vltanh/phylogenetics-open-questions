module

public import ReflectiveLevel.Results

@[expose] public section

namespace ReflectiveLevelChallenge

open ReflectiveLevel

variable {X : Type} [Fintype X] {s : ℕ}

/-- Lemma 1. Binary restriction preserves the exact triplets and does not increase level. -/
theorem restriction_preserves_profile (N : Network X s) (binary : Binary N)
    (Y : Finset X) (nonempty : Y.Nonempty) (k : ℕ) (cap : LevelAtMost N k) :
    ∃ (t : ℕ) (M : Network {x // x ∈ Y} t), Binary M ∧ LevelAtMost M k ∧
      ∀ a b c : {x // x ∈ Y}, Displays M a b c ↔ Displays N a.val b.val c.val := by
  exact ReflectiveLevel.restriction_preserves_profile N binary Y nonempty k cap

/-- Theorem 2. The optimum containing level is exactly the maximum quotient optimum. -/
theorem factor_containment (T : Profile X) (wf : WellFormed T) (dense : Dense T)
    (H : Hierarchy X) (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  exact ReflectiveLevel.factor_containment T wf dense H canonical uniform k

/-- Theorem 3. SN-trivial instances admit a witness with at most k reticulations
whenever they have a level-at-most-k consistent witness. -/
theorem sn_trivial_reticulation_bound (T : Profile X) (wf : WellFormed T) (dense : Dense T)
    (trivial : SNTrivial T) (k : ℕ) (feasible : ConsistentCap T k) :
    ∃ (t : ℕ) (N : Network X t), Binary N ∧ ReticulationCount N ≤ k ∧ Contains T (Displays N) := by
  exact ReflectiveLevel.sn_trivial_reticulation_bound T wf dense trivial k feasible

/-- Theorem 3. The q-1 reticulation universal construction supplies the finite search cap. -/
theorem universal_cap (q : ℕ) (nonempty : 1 ≤ q) :
    ∃ (t : ℕ) (N : Network (Fin q) t), Binary N ∧ ReticulationCount N ≤ q - 1 ∧
      ∀ a b c, DistinctTriple a b c → Displays N a b c := by
  exact ReflectiveLevel.universal_cap q nonempty

/-- Theorem 3. Vertex bound from the binary degree sums. -/
theorem binary_size (N : Network X s) (binary : Binary N) :
    s + 1 = 2 * Fintype.card X + 2 * ReticulationCount N := by
  exact ReflectiveLevel.binary_size N binary

/-- Theorem 4. Containment and reflection agree at either cap zero or cap one
under the reflective promise. -/
theorem cap_one_agreement (T : Profile X) (reflective : Reflective T) (k : ℕ) (bound : k ≤ 1) :
    ConsistentCap T k ↔ ReflectCap T k := by
  exact ReflectiveLevel.cap_one_agreement T reflective k bound

/-- Theorem 5. For the explicit five-taxon masks, the two minimum levels are two and three. -/
theorem five_taxon_gap :
    ConsistentCap Gap 2 ∧ ¬ ConsistentCap Gap 1 ∧ ReflectCap Gap 3 ∧ ¬ ReflectCap Gap 2 := by
  exact ReflectiveLevel.five_taxon_gap

/-- Theorem 2 background (van Iersel–Kelk, Observation 3).
A reflective profile has uniform triplet masks across distinct maximal SN children. -/
theorem reflective_uniform (T : Profile X) (H : Hierarchy X)
    (reflective : Reflective T) (canonical : ValidHierarchy T H) :
    UniformQuotients T H := by
  exact ReflectiveLevel.reflective_uniform T H reflective canonical

end ReflectiveLevelChallenge
