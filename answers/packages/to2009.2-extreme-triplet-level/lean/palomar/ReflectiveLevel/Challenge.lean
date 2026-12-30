module

public import ReflectiveLevel.HardDefs

@[expose] public section

open ReflectiveLevel Finset Sum

namespace ReflectiveLevelChallenge

theorem restriction_preserves_profile {X : Type} [Fintype X] {s : ℕ}
    (N : Network X s) (binary : Binary N)
    (Y : Finset X) (nonempty : Y.Nonempty) (k : ℕ) (cap : LevelAtMost N k) :
    ∃ (t : ℕ) (M : Network {x // x ∈ Y} t), Binary M ∧ LevelAtMost M k ∧
      ∀ a b c : {x // x ∈ Y}, Displays M a b c ↔ Displays N a.val b.val c.val := by
  sorry

theorem exact_profile_bound {X : Type} [Fintype X] {s : ℕ}
    (T : Profile X) (trivial : SNTrivial T) (N : Network X s) (binary : Binary N)
    (k : ℕ) (cap : LevelAtMost N k) (fits : Contains T (Displays N)) :
    ∃ t, ∃ M : Network X t, Binary M ∧ LevelAtMost M k ∧ ReticulationCount M ≤ k ∧
      Displays M = Displays N := by
  sorry

theorem sn_trivial_reticulation_bound {X : Type} [Fintype X]
    (T : Profile X) (_wf : WellFormed T) (_dense : Dense T)
    (trivial : SNTrivial T) (k : ℕ) (feasible : ConsistentCap T k) :
    ∃ (t : ℕ) (N : Network X t), Binary N ∧ ReticulationCount N ≤ k ∧ Contains T (Displays N) := by
  sorry

theorem canonical_hierarchy {X : Type} (T : Profile X) :
    ∃ H, ValidHierarchy T H := by
  sorry

theorem least_closure {X : Type} [Fintype X] (T : Profile X) (A : Finset X) :
    A ⊆ closure T A ∧ SNSet T (closure T A) ∧
      ∀ B, SNSet T B → A ⊆ B → closure T A ⊆ B := by
  sorry

theorem pair_closure {X : Type} [Fintype X] [DecidableEq X] (T : Profile X)
    (w : WellFormed T) (d : Dense T) (A : Finset X) (sn : SNSet T A) (big : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ closure T {x,y} = A := by
  sorry

theorem quotient_trivial {X : Type} [Fintype X] (T : Profile X)
    (wf : WellFormed T) (dense : Dense T) (H : Hierarchy X) (valid : ValidHierarchy T H)
    (A : Finset X) (sn : SNSet T A) (big : 2 ≤ A.card) :
    SNTrivial (Quotient T H A) := by
  sorry

theorem reflective_uniform {X : Type} [Fintype X]
    (T : Profile X) (H : Hierarchy X)
    (reflective : Reflective T) (canonical : ValidHierarchy T H) :
    UniformQuotients T H := by
  sorry

theorem factor_with_nonempty {X : Type} [Fintype X] (T : Profile X)
    (wf : WellFormed T) (dense : Dense T) (H : Hierarchy X)
    (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ConsistentCap T k ↔ Nonempty X ∧
      ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  sorry

theorem factor_containment {X : Type} [Fintype X] [Nonempty X]
    (T : Profile X) (wf : WellFormed T) (dense : Dense T)
    (H : Hierarchy X) (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  sorry

theorem factor_reflection {X : Type} [Fintype X] (T : Profile X)
    (wf : WellFormed T) (dense : Dense T) (H : Hierarchy X)
    (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ReflectCap T k ↔ Nonempty X ∧
      ∀ A, SNSet T A → 2 ≤ A.card → ReflectCap (Quotient T H A) k := by
  sorry

theorem empty_taxon_counterexample (k : ℕ) :
    ∃ (T : Profile Empty) (H : Hierarchy Empty),
      WellFormed T ∧ Dense T ∧ ValidHierarchy T H ∧ UniformQuotients T H ∧
      ¬ ConsistentCap T k ∧
      ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  sorry

theorem universal_cap (q : ℕ) (nonempty : 1 ≤ q) :
    ∃ (t : ℕ) (N : Network (Fin q) t), Binary N ∧ ReticulationCount N ≤ q - 1 ∧
      ∀ a b c, DistinctTriple a b c → Displays N a b c := by
  sorry

theorem binary_size {X : Type} [Fintype X] {s : ℕ}
    (N : Network X s) (binary : Binary N) :
    s + 1 = 2 * Fintype.card X + 2 * ReticulationCount N := by
  sorry

theorem code_count (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) :
    Fintype.card (Code X n) = n * (n ^ Fintype.card X * ((n + 1) * (n + 1)) ^ n) := by
  sorry

theorem complete_test {X : Type} [Fintype X] (T : Profile X) (k : ℕ) :
    TestCap T k ↔ Budget T k := by
  sorry

theorem detect_run {X : Type} (T : Profile X) (k : ℕ) (x : X) (h : Reflective T)
    (cf : CherryFree T) : Run T k x ↔ Deep T (sides k + 1) x := by
  sorry

theorem large_run {X : Type} [Fintype X] (T : Profile X) (k : ℕ)
    (h : Reflective T) (cf : CherryFree T) (fit : Budget T k)
    (large : limit k < Fintype.card X) : ∃ x, Run T k x := by
  sorry

theorem shorten_run {X : Type} [Fintype X] (T : Profile X) (k : ℕ) (x : X)
    (h : Reflective T) (cf : CherryFree T) (r : Run T k x) :
    Reflective (Minus T x) ∧ CherryFree (Minus T x) ∧ (Budget T k ↔ Budget (Minus T x) k) := by
  sorry

theorem verdict_exists {X : Type} [Fintype X] (T : Profile X) (k : ℕ) :
    ∃ answer, Verdict k T answer := by
  sorry

theorem verdict_correct {X : Type} [Fintype X] (T : Profile X) (k : ℕ) (answer : Bool)
    (h : Reflective T) (cf : CherryFree T) (v : Verdict k T answer) :
    answer = true ↔ Budget T k := by
  sorry

theorem level_test {X : Type} [Fintype X] (T : Profile X)
    (h : Reflective T) (H : Hierarchy X) (v : ValidHierarchy T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card → Local (Quotient T H A) k := by
  sorry

theorem rank_one_rigidity {X : Type} [Fintype X] {s : ℕ}
    (T : Profile X) (reflective : Reflective T) (trivial : SNTrivial T)
    (N : Network X s) (binary : Binary N) (low : ReticulationCount N ≤ 1)
    (fits : Contains T (Displays N)) : Displays N = T := by
  sorry

theorem cap_one_agreement {X : Type} [Fintype X]
    (T : Profile X) (reflective : Reflective T) (k : ℕ) (bound : k ≤ 1) :
    ConsistentCap T k ↔ ReflectCap T k := by
  sorry

theorem five_taxon_gap :
    ConsistentCap Gap 2 ∧ ¬ ConsistentCap Gap 1 ∧ ReflectCap Gap 3 ∧ ¬ ReflectCap Gap 2 := by
  sorry

theorem graft_gap {X : Type} [Fintype X] (f : X → Fin 5) (surj : Function.Surjective f)
    (U : Profile X) (tree : ReflectCap U 0) : Separated (Plant f U) := by
  sorry

theorem arbitrary_size_gap (n : ℕ) (large : 5 ≤ n) :
    ∃ T : Profile (Fin n), Separated T := by
  sorry

theorem comb_profile (n : ℕ) : ReflectCap (Hard.comb (n+1)) 0 := by
  sorry

theorem full_input {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (n : ℕ) :
    ReflectCap (Hard.Input G d U n) (2 * Fintype.card (Hard.Mob V D)) ∧
      SNTrivial (Hard.Input G d U n) := by
  sorry

theorem cover_upper {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (n : ℕ) (C : Finset V)
    (h : Hard.Cover G C) :
    Budget (Hard.Input G d U n) (Fintype.card (Hard.Mob V D) + 4 * C.card + 3) := by
  sorry

theorem cover_lower {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V)
    (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (b n : ℕ)
    (long : sides b < n) (fit : ConsistentCap (Hard.Input G d U n) b) :
    ∃ A : Finset (Hard.Copy V), A.card + 2 * Fintype.card (Hard.Mob V D) ≤ 2 * b ∧
      ∀ e : Hard.Copy D, Hard.endpoint G e false ∈ A ∨ Hard.endpoint G e true ∈ A := by
  sorry

theorem cover_equivalence {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V)
    (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (k : ℕ) :
    Hard.coverAt G k ↔ ConsistentCap (Hard.Instance G d U k) (Hard.threshold V D k) := by
  sorry

theorem vertex_cover_reduction {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V)
    (distinct : ∀ e, G e false ≠ G e true) (d : V) {n : ℕ}
    (order : Hard.Block V → Fin (n+1)) (inj : Function.Injective order) (k : ℕ) :
    Reflective (Hard.table G d order k) ∧ SNTrivial (Hard.table G d order k) ∧
      (Hard.coverAt G k ↔ ConsistentCap (Hard.table G d order k) (Hard.threshold V D k)) := by
  sorry

theorem instance_size (V D : Type) [Fintype V] [Fintype D] (k : ℕ) :
    Fintype.card (Hard.Mob V D) = 8 * Fintype.card V + 8 * Fintype.card D ∧
    Fintype.card (Hard.Label V D (Hard.span V D k)) =
      (8 * Fintype.card V + 1) * (5 * Hard.threshold V D k + 4) +
        Fintype.card (Hard.Mob V D) := by
  sorry

theorem local_certificates {X : Type} [Fintype X] (T : Profile X)
    (h : Reflective T) (H : Hierarchy X) (valid : ValidHierarchy T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card →
      TestCap (Quotient T H A) (min k (H.arity A - 1)) := by
  sorry

theorem cover_rounding {V D : Type} [Fintype V] [Fintype D]
    (G : D → Bool → V) (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (b : ℕ)
    (fit : ConsistentCap (Hard.Instance G d U (Fintype.card V)) b) :
    ∃ C : Finset V, Hard.Cover G C ∧ Fintype.card (Hard.Mob V D) + 4 * C.card ≤ b := by
  sorry

theorem cover_distortion {V D : Type} [Fintype V] [Fintype D]
    (G : D → Bool → V) (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (t L : ℕ)
    (ht : Hard.coverAt G t) (least : ∀ C, Hard.Cover G C → t ≤ C.card)
    (opt : ConsistentCap (Hard.Instance G d U (Fintype.card V)) L)
    (minL : ∀ b, ConsistentCap (Hard.Instance G d U (Fintype.card V)) b → L ≤ b) :
    Fintype.card (Hard.Mob V D) + 4 * t ≤ L ∧
    L ≤ Fintype.card (Hard.Mob V D) + 4 * t + 3 ∧
    (L - Fintype.card (Hard.Mob V D)) / 4 = t ∧
    ∀ b, ConsistentCap (Hard.Instance G d U (Fintype.card V)) b →
      ∃ C : Finset V, Hard.Cover G C ∧ C.card - t ≤ b - L := by
  sorry

theorem cubic_distortion (v e t L : ℕ) (positive : 0 < v) (cubic : 2 * e = 3 * v)
    (covers : e ≤ 3 * t) (lb : 8 * v + 8 * e + 4 * t ≤ L)
    (ub : L ≤ 8 * v + 8 * e + 4 * t + 3) :
    L ≤ 47 * t ∧ 22 * v ≤ L := by
  sorry

theorem recover_access {V D : Type} [Fintype V] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0)
    (n : ℕ) (m : Hard.Mob V D) (z : Hard.Zone V) (i j : Fin n) :
    Hard.Input G d U n (inl (z,j)) (inr m) (inl (z,i)) ↔
    Hard.allowed G m z ∧ i < j := by
  sorry

theorem recover_mobile {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0)
    (n : ℕ) (large : 3 ≤ n) (x : Hard.Label V D n) :
    (∃ m, x = inr m) ↔
    ∃ y, x ≠ y ∧ ∀ z, DistinctTriple x y z →
      Hard.Input G d U n x y z ∧ Hard.Input G d U n x z y ∧ Hard.Input G d U n y z x := by
  sorry

theorem cubic_approximation {ι : Type} (S : Finset ι) (ne : S.Nonempty)
    (v t c : ι → ℕ) (bounds : ∀ i ∈ S,
      (6 ≤ v i ∧ v i = 2 * t i ∧ c i = t i) ∨
      (4 ≤ v i ∧ v i + 2 ≤ 2 * t i ∧ 3 * c i ≤ 2 * v i + 1))
    (L b : ℕ) (lb : 20 * (∑ i ∈ S, v i) + 4 * (∑ i ∈ S, t i) ≤ L)
    (cost : b ≤ 20 * (∑ i ∈ S, v i) + 4 * (∑ i ∈ S, c i) + 3) :
    92 * b ≤ 95 * L := by
  sorry

end ReflectiveLevelChallenge
