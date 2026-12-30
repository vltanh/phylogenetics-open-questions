module

public import LevelOneCover

set_option autoImplicit false

@[expose] public section

namespace LevelOneCoverChallenge

open LevelOneCover LevelOneCover.Network

theorem tree_common_survivor (N T : Network) (htree : N.Tree) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  exact LevelOneCover.tree_common_survivor N T htree hdisplay

theorem level_one_orchard (N : Network) (hlevel : LevelOne N) :
    ∃ S, MinimalReduction N S := by
  exact LevelOneCover.level_one_orchard N hlevel

theorem long_shortcut_obstructs_triple (N : Network) (hlevel : LevelOne N)
    (hbad : LongShortcut N) :
    ∃ T : Network, N.Displays T ∧ T.leaves.card = 3 ∧ ¬CommonMinimal N T := by
  exact LevelOneCover.long_shortcut_obstructs_triple N hlevel hbad

theorem short_galls_common_survivor (N T : Network) (hlevel : LevelOne N)
    (hgood : ¬LongShortcut N) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  exact LevelOneCover.short_galls_common_survivor N T hlevel hgood hdisplay

theorem level_one_finite_cover (N : Network) (hlevel : LevelOne N) :
    (FiniteCover N ↔ ¬LongShortcut N) ∧ (TripleCover N ↔ FiniteCover N) := by
  exact LevelOneCover.level_one_finite_cover N hlevel

theorem display_representatives (N T : Network) (h : N.Phylo) :
    (T ∈ N.byRouting ↔ N.TreeDisplay T) ∧
      (T ∈ N.localTrees ↔ N.TreeDisplay T) ∧ (T ∈ N.residuals ↔ N.Display T) := by
  exact LevelOneCover.display_representatives N T h

theorem display_transitive (N M T : Network) (a : N.Display M) (d : M.Display T) :
    N.Display T := by
  exact LevelOneCover.display_transitive N M T a d

theorem row_length (b : Bool) (N : Network) (S : List Pair) (h : N.Phylo)
    (s : effective b N S) :
    S.length + (advanceAll b N S).arcs.card ≤ N.arcs.card ∧
      ((advanceAll b N S).arcs = ∅ → Row b N S) := by
  exact LevelOneCover.row_length b N S h s

theorem prescribe_leaf (b : Bool) (N : Network) (S : List Pair) (x : ℕ)
    (h : N.Phylo) (s : Row b N S) (l : x ∈ N.leaves) :
    ∃ I, Row b N I ∧ (advanceAll b N I).root = x := by
  exact LevelOneCover.prescribe_leaf b N S x h s l

theorem survivor_alignment (b : Bool) (N T : Network) (h : N.Phylo) (t : T.Phylo)
    (m : T.leaves ⊆ N.leaves) :
    (∃ S, Row b N S ∧ (advanceAll b T S).arcs = ∅) ↔ Aligned b N T := by
  exact LevelOneCover.survivor_alignment b N T h t m

theorem small_targets (b : Bool) (N T : Network) (h : N.Phylo) (t : T.Phylo)
    (o : T.OneParent) (m : T.leaves ⊆ N.leaves) (q : T.leaves.card ≤ 2)
    (r : ∃ S, Row b N S) : Aligned b N T := by
  exact LevelOneCover.small_targets b N T h t o m q r

theorem tree_mark (b : Bool) (T : Network) (p : Pair) (h : T.Phylo) (o : T.OneParent) :
    (advance b T p).leaves = T.mark T.leaves p := by
  exact LevelOneCover.tree_mark b T p h o

theorem survivor_cover_bound (b : Bool) (N : Network) (h : N.Phylo)
    (f : FiniteOrchardCover b N) :
    ∃ F : Finset (List Pair), F.card ≤ N.routings.card * (2 ^ N.leaves.card - 1) ∧
      (∀ S ∈ F, Row b N S) ∧ ∀ T, N.Shows T → ∃ S ∈ F,
        (advanceAll b T S).arcs = ∅ ∧ (advanceAll b N S).root = (advanceAll b T S).root := by
  exact LevelOneCover.survivor_cover_bound b N h f

theorem shared_survivor (b : Bool) (N : Network) (S : List Pair) (x : ℕ)
    (h : N.Phylo) (s : Row b N S) (m : x ∈ N.leaves) :
    ∃ I, Row b N I ∧ (advanceAll b N I).root = x ∧
      ∀ T : Network, T.Phylo → (advanceAll b T S).arcs = ∅ → (advanceAll b T S).root = x →
        (advanceAll b T I).arcs = ∅ ∧ (advanceAll b T I).root = x := by
  exact LevelOneCover.shared_survivor b N S x h s m

theorem aligned_size (b : Bool) (N : Network) (h : N.Phylo)
    (F : Finset (List Pair)) (r : ∀ S ∈ F, Row b N S)
    (f : ∀ T, N.Shows T → ∃ S ∈ F, (advanceAll b T S).arcs = ∅) :
    ∃ G : Finset (List Pair), G.card ≤ F.card * N.leaves.card ∧
      (∀ I ∈ G, Row b N I) ∧ ∀ T, N.Shows T → ∃ I ∈ G,
        (advanceAll b T I).arcs = ∅ ∧ (advanceAll b N I).root = (advanceAll b T I).root := by
  exact LevelOneCover.aligned_size b N h F r f

theorem aligned_lower (b : Bool) (N : Network) (h : N.Phylo)
    (G : Finset (List Pair)) (f : ∀ T, N.Shows T → ∃ I ∈ G,
      (advanceAll b T I).arcs = ∅ ∧ (advanceAll b N I).root = (advanceAll b T I).root) :
    N.leaves.card ≤ G.card := by
  exact LevelOneCover.aligned_lower b N h G f

theorem finite_iff_trap_free (b : Bool) (N : Network) (h : N.Phylo) :
    FiniteOrchardCover b N ↔ ¬Obstructed b N := by
  exact LevelOneCover.finite_iff_trap_free b N h

theorem mask_decision (b : Bool) (N : Network) (h : N.Phylo) :
    (maskTest b N = true ↔ FiniteOrchardCover b N) ∧
      (routedTest b N = true ↔ FiniteOrchardCover b N) ∧
      (coverTest b N = true ↔ FiniteOrchardCover b N) := by
  exact LevelOneCover.mask_decision b N h

theorem state_count (N : Network) :
    N.routings.card * N.residuals.card * N.leaves.powerset.card ≤
      2 ^ (N.ambiguous.card + N.arcs.card + N.leaves.card) := by
  exact LevelOneCover.state_count N

theorem cut_factorization (b : Bool) (B H : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    FiniteOrchardCover b (B.fill x H) ↔ FiniteOrchardCover b B ∧ FiniteOrchardCover true H := by
  exact LevelOneCover.cut_factorization b B H x l h g r

theorem bounded_cut_factorization (b : Bool) (B H : Network) (x k : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    TestedThrough b (B.fill x H) k ↔ TestedThrough b B k ∧ TestedThrough true H k := by
  exact LevelOneCover.bounded_cut_factorization b B H x k l h g r

theorem orchard_characterization (b : Bool) (N : Network) :
    Assembled b N ↔ N.Phylo ∧ FiniteOrchardCover b N := by
  exact LevelOneCover.orchard_characterization b N

theorem obstruction_width (b : Bool) (N : Network) (k : ℕ)
    (a : Width k N) : TestedThrough b N k ↔ FiniteOrchardCover b N := by
  exact LevelOneCover.obstruction_width b N k a

theorem failure_interval (b : Bool) (N : Network) (k : ℕ) (a : Width k N)
    (r : ∃ S, Row b N S) (f : ¬FiniteOrchardCover b N) :
    ∃ T, N.Shows T ∧ 3 ≤ T.leaves.card ∧ T.leaves.card ≤ k ∧
      ∀ S, Row b N S → (advanceAll b T S).arcs ≠ ∅ := by
  exact LevelOneCover.failure_interval b N k a r f

theorem phylogenetic_tree_cover (b : Bool) (N : Network) (h : N.Phylo) (o : N.OneParent) :
    FiniteOrchardCover b N ∧ ∀ T, N.Shows T → Aligned b N T := by
  exact LevelOneCover.phylogenetic_tree_cover b N h o

theorem reachable_switchings (b : Bool) (N : Network) (h : N.Phylo)
    (a : ∀ A ∈ N.routings, ∃ S, effective b N S ∧ advanceAll b N S = N.readout A N.leaves) :
    FiniteOrchardCover b N := by
  exact LevelOneCover.reachable_switchings b N h a

theorem binary_conventions (N : Network) (b : Bool) (h : N.Binary) :
    N.Phylo ∧ (∀ p, advance b N p = N.pick p) ∧
      (FiniteOrchardCover b N ↔ FiniteCover N) := by
  exact LevelOneCover.binary_conventions N b h

theorem binary_cover_test (N : Network) (h : N.Binary) :
    (N.localTest = true ↔ FiniteCover N) ∧
      (N.Generated ↔ FiniteCover N) := by
  exact LevelOneCover.binary_cover_test N h

theorem simultaneous_test (N T : Network) (h : N.Binary) (t : T.Binary)
    (d : T.leaves ⊆ N.leaves) :
    (pairTest N.arcs.card N T = true ↔ CommonMinimal N T) ∧
      (CommonMinimal N T ↔ CommonSurvives N T) := by
  exact LevelOneCover.simultaneous_test N T h t d

theorem binary_small (N T : Network) (S : List Pair) (h : N.Binary)
    (a : MinimalReduction N S) (t : T.Tree) (d : T.leaves ⊆ N.leaves)
    (m : T.leaves.card ≤ 2) : CommonSurvives N T := by
  exact LevelOneCover.binary_small N T S h a t d m

theorem binary_substitution (B H : Network) (x k : ℕ)
    (l : B.Link x H) (h : B.Binary) (g : H.Binary) :
    (FiniteCover (B.fill x H) ↔ FiniteCover B ∧ FiniteCover H) ∧
      (BoundedCover (B.fill x H) k ↔ BoundedCover B k ∧ BoundedCover H k) := by
  exact LevelOneCover.binary_substitution B H x k l h g

theorem stacked_quartet :
    Counter.stack.Binary ∧ Counter.stack.reticulations.card = 2 ∧
    (∃ S, MinimalReduction Counter.stack S) ∧ ¬LevelOne Counter.stack ∧
    TripleCover Counter.stack ∧
    (∀ T, Counter.stack.Displays T → T.leaves = Counter.stack.leaves →
      CommonMinimal Counter.stack T) ∧
    Counter.stack.Displays Counter.quartet ∧ Counter.quartet.leaves.card = 4 ∧
    ¬CommonMinimal Counter.stack Counter.quartet ∧ ¬FiniteCover Counter.stack := by
  exact LevelOneCover.stacked_quartet

theorem unique_bad_shape (T : Network) (d : Counter.stack.Displays T) :
    ¬CommonMinimal Counter.stack T ↔ T.leaves = Counter.quartet.leaves ∧
      T.hierarchy T.arcs T.leaves =
        Counter.quartet.hierarchy Counter.quartet.arcs Counter.quartet.leaves := by
  exact LevelOneCover.unique_bad_shape T d

theorem root_convention_matters :
    Counter.fan.Phylo ∧ Counter.fan.outDegree Counter.fan.root = 3 ∧
    (∃ S, Row false Counter.fan S) ∧
    ¬FiniteOrchardCover false Counter.fan ∧ FiniteOrchardCover true Counter.fan := by
  exact LevelOneCover.root_convention_matters

theorem projection_of_display (B H M : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) :
    (B.fill x H).TreeDisplay M ↔
      (B.TreeDisplay M ∧ x ∉ M.leaves) ∨
      ∃ T U, B.TreeDisplay T ∧ H.TreeDisplay U ∧ x ∈ T.leaves ∧ M = T.fill x U := by
  exact LevelOneCover.projection_of_display B H M x l h g

theorem occupied_cut (b : Bool) (B H T U : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (u : H.TreeDisplay U) (m : x ∈ T.leaves) :
    Joint b (B.fill x H) (T.fill x U) ↔ Joint b B T ∧ Joint true H U := by
  exact LevelOneCover.occupied_cut b B H T U x l h g r t u m

theorem orchard_cut (b : Bool) (B H : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    (∃ S, Row b (B.fill x H) S) ↔ (∃ S, Row b B S) ∧ (∃ S, Row true H S) := by
  exact LevelOneCover.orchard_cut b B H x l h g r

theorem vacant_cut (b : Bool) (B H T : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (m : x ∉ T.leaves) :
    Joint b (B.fill x H) T ↔ Joint b B T ∧ (∃ S, Row true H S) := by
  exact LevelOneCover.vacant_cut b B H T x l h g r t m

theorem least_failure_projection (b : Bool) (B H T U : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (u : H.TreeDisplay U) (m : x ∈ T.leaves)
    (f : ¬ Joint b (B.fill x H) (T.fill x U))
    (q : TestedThrough b (B.fill x H) ((T.fill x U).leaves.card - 1)) :
    (U.leaves.card = 1 ∧ ¬ Joint b B T) ∨ (T.leaves.card = 1 ∧ ¬ Joint true H U) := by
  exact LevelOneCover.least_failure_projection b B H T U x l h g r t u m f q

theorem failed_mask (b : Bool) (N : Network) (A : Finset Arc) (Y : Finset ℕ)
    (h : N.Phylo) (a : A ∈ N.routings) (m : Y ∈ N.leaves.powerset.erase ∅) :
    ¬Joint b N (N.readout A Y) ↔
      ∃ F, Trap b N (N.readout A N.leaves) Y F ∧
        F.card ≤ 2 ^ (N.arcs.card + N.leaves.card) := by
  exact LevelOneCover.failed_mask b N A Y h a m

theorem certificate_form (b : Bool) (N : Network) (h : N.Phylo) :
    FiniteOrchardCover b N ↔ ∀ A ∈ N.routings, ∀ Y ∈ N.leaves.powerset.erase ∅,
      ∃ S, S.length ≤ N.arcs.card ∧ effective b N S ∧
        (advanceAll b N S).arcs = ∅ ∧ (advanceAll b (N.readout A Y) S).arcs = ∅ := by
  exact LevelOneCover.certificate_form b N h

theorem first_failure_at_cut (b : Bool) (B H : Network) (x k : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    (TestedThrough b (B.fill x H) (k - 1) ∧ ¬TestedThrough b (B.fill x H) k) ↔
      (TestedThrough b B (k - 1) ∧ TestedThrough true H (k - 1)) ∧
      (¬TestedThrough b B k ∨ ¬TestedThrough true H k) := by
  exact LevelOneCover.first_failure_at_cut b B H x k l h g r

theorem hierarchy_iso (T U : Network) (t : T.Phylo) (o : T.OneParent) (u : U.Phylo) (p : U.OneParent) :
    T.hierarchy T.arcs T.leaves = U.hierarchy U.arcs U.leaves ↔ IsoOnLeaves T U := by
  exact LevelOneCover.hierarchy_iso T U t o u p

theorem displayed_tree_iso (N T : Network) (h : N.Phylo) :
    N.Shows T ↔ ∃ U ∈ N.byRouting, IsoOnLeaves U T := by
  exact LevelOneCover.displayed_tree_iso N T h

theorem binary_displays (N T : Network) (h : N.Binary) : N.Displays T ↔ N.Shows T := by
  exact LevelOneCover.binary_displays N T h

end LevelOneCoverChallenge
