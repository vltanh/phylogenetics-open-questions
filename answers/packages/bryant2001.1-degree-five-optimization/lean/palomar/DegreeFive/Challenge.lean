module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace DegreeFive

variable {α : Type*} [DecidableEq α]

/-- The rooted weak-hierarchy property. All three twofold-only intersections
cannot be nonempty. This is weaker than weak compatibility of the splits. -/
def WeakHierarchy (C : Finset (Finset α)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C,
    (A ∩ B) \ D = ∅ ∨ (A ∩ D) \ B = ∅ ∨ (B ∩ D) \ A = ∅

/-- A split with side `A` separates the first taxon pair from the second. -/
def SplitDisplays (A : Finset α) (a b c d : α) : Prop :=
  (a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A) ∨
  (c ∈ A ∧ d ∈ A ∧ a ∉ A ∧ b ∉ A)

/-- The three resolutions of one four-taxon support are all split-displayed. -/
def AllThreeQuartets (C : Finset (Finset α)) (a b c d : α) : Prop :=
  (∃ A ∈ C, SplitDisplays A a b c d) ∧
  (∃ B ∈ C, SplitDisplays B a c b d) ∧
  (∃ D ∈ C, SplitDisplays D a d b c)

/-- The standard four-taxon characterization of weak split compatibility. -/
def WeaklyCompatible (C : Finset (Finset α)) : Prop :=
  ∀ a b c d : α, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ AllThreeQuartets C a b c d

/-- Closure in the input clusters, with an explicit finite ambient set. -/
noncomputable def hull (U : Finset α) (C : Finset (Finset α))
    (A : Finset α) : Finset α := by
  classical
  exact U.filter (fun x => ∀ D ∈ C, A ⊆ D → x ∈ D)

/-- Both nonempty sides of a residual split are actual input clusters. -/
def ResidualSide (C : Finset (Finset α)) (R A : Finset α) : Prop :=
  A ∈ C ∧ A.Nonempty ∧ A ⊂ R ∧ R \ A ∈ C

/-- One side per residual split, oriented to avoid a specified taxon. -/
noncomputable def residualSides (C : Finset (Finset α)) (R : Finset α)
    (a : α) : Finset (Finset α) := by
  classical
  exact C.filter (fun A => ResidualSide C R A ∧ a ∉ A)

noncomputable def residualEntries (C : Finset (Finset α)) (R : Finset α) :
    Finset (Finset α) :=
  if h : R.Nonempty then residualSides C R (Classical.choose h) else ∅

def side (R A : Finset α) (b : Bool) : Finset α :=
  if b then A else R \ A

abbrev Cube := Bool × Bool × Bool

def code (A B D : Finset α) (x : α) : Cube :=
  (decide (x ∈ A), decide (x ∈ B), decide (x ∈ D))

def CubeWeak (P : Finset Cube) : Prop :=
  ∀ a b c : Bool,
    ¬ ((a, b, !c) ∈ P ∧ (a, !b, c) ∈ P ∧ (!a, b, c) ∈ P)

def CubeCross (P : Finset Cube) : Prop :=
  ∀ a b : Bool, ∃ c : Bool, (a, b, c) ∈ P

def gate (i : Fin 6) (a b : Bool) : Bool :=
  match i.val with
  | 0 => false
  | 1 => true
  | 2 => a
  | 3 => !a
  | 4 => b
  | _ => !b

def Cross (R A B : Finset α) : Prop :=
  ∀ a b : Bool, (side R A a ∩ side R B b).Nonempty

/-- A literal cluster partition, with unordered and distinct child clusters. -/
def Partition (C : Finset (Finset α)) (P : Finset (Finset α))
    (V : Finset α) : Prop :=
  P ⊆ C ∧ (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  P.biUnion id = V

/-- The four taxon coordinates determine a parent and two children. -/
abbrev Signature (α : Type*) := (α × α) × (α × α)

noncomputable def parent (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) : Finset α := hull U C {s.1.1, s.2.1}

noncomputable def child₁ (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) : Finset α := hull U C {s.1.1, s.1.2}

noncomputable def child₂ (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) : Finset α := hull U C {s.2.1, s.2.2}

def signatures (U : Finset α) : Finset (Signature α) :=
  (U ×ˢ U) ×ˢ (U ×ˢ U)

noncomputable def residual (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) (E : Finset (Finset α)) : Finset α :=
  parent U C s \ (child₁ U C s ∪ child₂ U C s ∪ E.biUnion id)

/-- One residual list entry produces a candidate complete partition. -/
noncomputable def assemble (U : Finset α) (C : Finset (Finset α))
    (s : Signature α) (E : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  insert (child₁ U C s) (insert (child₂ U C s)
    (insert A (insert (residual U C s E \ A) E)))

noncomputable def candidates (U : Finset α) (C : Finset (Finset α))
    (r : ℕ) : Finset (Finset (Finset α)) :=
  (signatures U).biUnion (fun s =>
    (C.powersetCard (r - 4)).biUnion (fun E =>
      (residualEntries C (residual U C s E)).image (assemble U C s E)))

noncomputable def decompositions (C : Finset (Finset α))
    (r : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact (C.powersetCard r).filter (fun P =>
    Partition C P (P.biUnion id) ∧ P.biUnion id ∈ C)

noncomputable def enumerated (U : Finset α) (C : Finset (Finset α))
    (r : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact (candidates U C r).filter (fun P =>
    P.card = r ∧ Partition C P (P.biUnion id) ∧ P.biUnion id ∈ C)

def degreeFiveBudget (n k : ℕ) : ℕ :=
  n ^ 4 * k + n * k ^ 2 + n ^ 2 * (n ^ 3 + n ^ 4 + 2 * n ^ 5)

def nonCircularExample : Finset (Finset (Fin 5)) :=
  {{1}, {2}, {3}, {4}, {1,2,3,4}, {1,2}, {1,3}, {1,4}}

/-- A finite multiclass cube, with two distinct labels at each selected taxon. -/
def NShatters {n q : ℕ} (F : Finset (Fin n → Fin q))
    (I : Finset (Fin n)) : Prop :=
  ∃ lo hi : Fin n → Fin q,
    (∀ x ∈ I, lo x ≠ hi x) ∧
    ∀ S ⊆ I, ∃ f ∈ F, ∀ x ∈ I, f x = if x ∈ S then lo x else hi x

/-- An upper bound on Natarajan dimension, without taking an infinite supremum. -/
def NDimLE {n q : ℕ} (F : Finset (Fin n → Fin q)) (d : ℕ) : Prop :=
  ∀ I, NShatters F I → I.card ≤ d

/-- Child fibers are used directly; the distinguished outside color is complemented. -/
def orientedFiber {n q : ℕ} (z c : Fin q) (f : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter (fun x => if c = z then f x ≠ c else f x = c)

def ValidColoring {n q : ℕ} (C : Finset (Finset (Fin n))) (z : Fin q)
    (f : Fin n → Fin q) : Prop :=
  ∀ c, orientedFiber z c f ∈ C

noncomputable def validColorings {n q : ℕ} (C : Finset (Finset (Fin n)))
    (z : Fin q) : Finset (Fin n → Fin q) := by
  classical
  exact Finset.univ.filter (ValidColoring C z)

/-- Restrict a cluster to the first `n` taxa. -/
def traceOne {n : ℕ} (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x.castSucc ∈ A)

/-- Empty traces are retained throughout the prefix enumeration. -/
def traceClusters {n : ℕ} (C : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin n)) := insert ∅ (C.image traceOne)

/-- Extend every old coloring by each possible label, and test the new traces. -/
noncomputable def prefixStep {n q : ℕ} (C : Finset (Finset (Fin (n + 1))))
    (z : Fin q) (F : Finset (Fin n → Fin q)) : Finset (Fin (n + 1) → Fin q) := by
  classical
  exact ((F ×ˢ Finset.univ).image (fun p => Fin.snoc p.1 p.2)).filter (ValidColoring C z)

noncomputable def prefixEnum {q : ℕ} (z : Fin q) :
    (n : ℕ) → Finset (Finset (Fin n)) → Finset (Fin n → Fin q)
  | 0, C => validColorings C z
  | n + 1, C => prefixStep C z (prefixEnum z n (traceClusters C))

/-- Forget positive color labels to recover an unordered child family. -/
def decoded {n q : ℕ} (z : Fin q) (f : Fin n → Fin q) : Finset (Finset (Fin n)) :=
  (Finset.univ.erase z).image (fun c => orientedFiber z c f)

/-- The complete unordered table obtained by decoding prefix colorings. -/
noncomputable def coloredDecompositions {n : ℕ} (C : Finset (Finset (Fin n)))
    (r : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact ((prefixEnum (0 : Fin (r + 1)) n C).image (decoded 0)).filter
    (fun P => P.card = r ∧ ∀ A ∈ P, A.Nonempty)

end DegreeFive
-- END SHARED DEFINITIONS

namespace DegreeFiveChallenge
open DegreeFive
variable {α : Type*} [DecidableEq α]

/- Lemma A.1: pair generation. -/
theorem pair_generated {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (A : Finset α) (hA : A.Nonempty) (hAU : A ⊆ U) :
    ∃ a ∈ A, ∃ b ∈ A, hull U C {a, b} = hull U C A := by
  sorry

/- Lemma A.1: cluster cardinality. -/
theorem cluster_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    C.card ≤ U.card ^ 2 := by
  sorry

/- Lemma B.1: finite Boolean-cube calculation. -/
theorem cube_classification : ∀ P : Finset Cube, CubeWeak P → CubeCross P →
    ∃ i : Fin 6, ∀ p ∈ P, p.2.2 = gate i p.1 p.2.1 := by
  sorry

/- Lemma B.1: crossing rigidity. -/
theorem crossing_residual_classification {C : Finset (Finset α)}
    (hW : WeakHierarchy C) {R A B D : Finset α}
    (hA : ResidualSide C R A) (hB : ResidualSide C R B)
    (hD : ResidualSide C R D) (hc : Cross R A B) :
    D = A ∨ D = R \ A ∨ D = B ∨ D = R \ B := by
  sorry

/- Theorem B.2: linear residual lists. -/
theorem residual_entries_count {C : Finset (Finset α)} (hW : WeakHierarchy C)
    (R : Finset α) : (residualEntries C R).card ≤ 2 * R.card := by
  sorry

/- Lemma A.2: two-child signatures. -/
theorem two_child_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 2 ≤ P.card) :
    ∃ s ∈ signatures U,
      parent U C s = V ∧ child₁ U C s ∈ P ∧ child₂ U C s ∈ P ∧
      child₁ U C s ≠ child₂ U C s := by
  sorry

/- Theorem C.1: completeness witness. -/
theorem decomposition_signature {U V : Finset α} {C P : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (hV : V ∈ C) (hP : Partition C P V) (hr : 4 ≤ P.card) :
    ∃ s ∈ signatures U, ∃ E ∈ C.powersetCard (P.card - 4),
      ∃ A ∈ residualEntries C (residual U C s E),
        parent U C s = V ∧ assemble U C s E A = P := by
  sorry

/- Theorem C.1: exact filtered enumeration. -/
theorem enumeration_exact {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) : enumerated U C r = decompositions C r := by
  sorry

/- Theorem C.1: explicit count. -/
theorem decomposition_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U)
    (r : ℕ) (hr : 4 ≤ r) :
    (decompositions C r).card ≤ 2 * U.card ^ 5 * C.card.choose (r - 4) := by
  sorry

/- Appendix C: specialized degree-five table bound. -/
theorem degree_five_decompositions {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    (decompositions C 4).card ≤ 2 * U.card ^ 5 := by
  sorry

/- Appendix C: scalar operation envelope. -/
theorem degree_five_budget {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n ^ 2) :
    degreeFiveBudget n k ≤ 6 * n ^ 7 := by
  sorry

/- Appendix C: residual-list exponent. -/
theorem degree_exponent {n k d : ℕ} (hk : k ≤ n ^ 2) (hd : 5 ≤ d) :
    n ^ 7 * k ^ (d - 5) ≤ n ^ (2 * d - 3) := by
  sorry

/- Proposition C.2: strict scope witness. -/
theorem strict_scope_example : WeakHierarchy nonCircularExample ∧
    ¬ WeaklyCompatible nonCircularExample := by
  sorry

/- Lemma 2.1: complete finite statement. -/
theorem multiclass_sauer (q n d : ℕ) (z : Fin q)
    (F : Finset (Fin n → Fin q)) (hF : NDimLE F d) :
    F.card ≤ (q * q + 1) ^ d * (n + 1) ^ d := by
  sorry

/- Lemma 2.2: complete finite statement. -/
theorem cube_label_degree {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) {z : Fin q} {F : Finset (Fin n → Fin q)}
    (hF : ∀ f ∈ F, ValidColoring C z f)
    {I : Finset (Fin n)} {lo hi : Fin n → Fin q}
    (hneq : ∀ x ∈ I, lo x ≠ hi x)
    (hcube : ∀ S ⊆ I, ∃ f ∈ F, ∀ x ∈ I,
      f x = if x ∈ S then lo x else hi x) (c : Fin q) :
    (I.filter (fun x => lo x = c ∨ hi x = c)).card ≤ 2 := by
  sorry

/- Theorem 2.3: complete finite statement. -/
theorem weak_hierarchy_ndim {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) (F : Finset (Fin n → Fin q))
    (hF : ∀ f ∈ F, ValidColoring C z f) : NDimLE F q := by
  sorry

/- Theorem 2.3: complete finite statement. -/
theorem coloring_count {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) :
    (validColorings C z).card ≤ (q * q + 1) ^ q * (n + 1) ^ q := by
  sorry

/- Theorem 2.3: complete finite statement. -/
theorem all_degree_decomposition_count {n : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (r : ℕ) :
    (decompositions C r).card ≤
      ((r + 1) * (r + 1) + 1) ^ (r + 1) * (n + 1) ^ (r + 1) := by
  sorry

/- Theorem 3.1: complete finite statement. -/
theorem weak_trace {n : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hW : WeakHierarchy C) : WeakHierarchy (traceClusters C) := by
  sorry

/- Theorem 3.1: complete finite statement. -/
theorem prefix_step_exact {n q : ℕ} (C : Finset (Finset (Fin (n + 1))))
    (z : Fin q) :
    prefixStep C z (validColorings (traceClusters C) z) = validColorings C z := by
  sorry

/- Theorem 3.1: complete finite statement. -/
theorem prefix_enum_exact {q : ℕ} (z : Fin q) (n : ℕ) :
    ∀ C : Finset (Finset (Fin n)), prefixEnum z n C = validColorings C z := by
  sorry

/- Theorem 3.1: complete finite statement. -/
theorem colored_enumeration_exact {n : ℕ} (C : Finset (Finset (Fin n))) (r : ℕ) :
    coloredDecompositions C r = decompositions C r := by
  sorry

/- Theorem 3.1: complete finite statement. -/
theorem prefix_count {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) :
    (prefixEnum z n C).card ≤ (q * q + 1) ^ q * (n + 1) ^ q := by
  sorry

/- Lemma A.3: complete finite statement. -/
theorem weak_iff_pair_closure {U : Finset α} {C : Finset (Finset α)}
    (hC : ∀ A ∈ C, A ⊆ U) :
    WeakHierarchy C ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
        c ∈ hull U C {a,b} ∨ b ∈ hull U C {a,c} ∨ a ∈ hull U C {b,c} := by
  sorry

end DegreeFiveChallenge
