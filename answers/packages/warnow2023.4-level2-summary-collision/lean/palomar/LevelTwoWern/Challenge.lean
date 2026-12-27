module
public import LevelTwoWern.Defs
public import LevelTwoWern.Scaffold
public import LevelTwoWern.Arms
public import LevelTwoWern.Template
public import LevelTwoWern.Frame
public import LevelTwoWern.FactorDefs
public import LevelTwoWern.SupportDefs
public import LevelTwoWern.PoolingDefs
public section

namespace LevelTwoWernChallenge
open Finset
open scoped Classical

section
open LevelTwoWern
theorem graft_simple (N : Network) (hn : N = firstNet ∨ N = secondNet) (k : ℕ) :
    SimpleSuppression (graft N k) := by
  sorry
end

section
open LevelTwoWern
theorem seven_port_collision :
    Valid firstNet ∧ Valid secondNet ∧ ExactLevelTwo firstNet ∧ ExactLevelTwo secondNet ∧
    GirthSix firstNet ∧ GirthSix secondNet ∧ ¬ UnrootedIso firstNet secondNet ∧
    Clades firstNet = Clades secondNet ∧ GainSets firstNet = GainSets secondNet ∧
    ∀ a b c d, Displays firstNet a b c d ↔ Displays secondNet a b c d := by
  sorry
end

section
open LevelTwoWern
theorem grafted_collision (k : ℕ) :
    let N := graft firstNet k
    let M := graft secondNet k
    N.leaves.card = 7 + k ∧ N.leaves = M.leaves ∧
    Valid N ∧ Valid M ∧ ExactLevelTwo N ∧ ExactLevelTwo M ∧
    GirthSix N ∧ GirthSix M ∧ ¬ UnrootedIso N M ∧ Clades N = Clades M ∧
    GainSets N = GainSets M ∧
    ∀ a b c d, Displays N a b c d ↔ Displays M a b c d := by
  sorry
end

section
open LevelTwoWern
theorem conditional_one_gain_collision :
    ∃ p q : JointGain, PositiveJointGain firstNet p ∧ PositiveJointGain secondNet q ∧
      ∀ C, ObservedGain firstNet p C = ObservedGain secondNet q C := by
  sorry
end

section
open LevelTwoWern
theorem irreversible_separation (t u : TwoSwitches → ℝ) (s v : Arc → ℝ)
    (first : IrreversibleParams firstNet t s) (second : IrreversibleParams secondNet u v) :
    0 < absenceDet firstNet t s ∧ absenceDet secondNet u v < 0 ∧
    ∃ C : Finset ℕ, C ⊆ {0,1,3,5} ∧ C.card ≤ 2 ∧
      absence firstNet t s C ≠ absence secondNet u v C := by
  sorry
end

section
open LevelTwoWern
theorem level_two_needs_six (N : Network) (valid : Valid N) (simple : SimpleSuppression N)
    (level : ExactLevelTwo N) (girth : GirthSix N) : 6 ≤ N.leaves.card := by
  sorry
end

section
open LevelTwoWern
theorem six_leaf_shape (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (g : GirthSix N) (hl : N.leaves.card = 6) (level : ExactLevelTwo N) :
    Nonempty (Frame N) ∧ N.contacts.card = 2 := by
  sorry
end

section
open LevelTwoWern
theorem transfer_support (N M : Network) (S : Finset ℕ) (tip : ℕ → ℕ)
    (v : Valid N) (w : Valid M) (sn : S ⊆ N.leaves) (sm : S ⊆ M.leaves)
    (gains : GainSets N ⊆ GainSets M) (few : (Repeated S tip).card ≤ 2)
    (pat : Supports N S tip) : Supports M S tip := by
  sorry
end

section
open LevelTwoWern
theorem suppression_counterexample :
    ∃ N : Network, Valid N ∧ ExactLevelTwo N ∧ GirthSix N ∧ N.leaves.card = 4 ∧
      ¬ SimpleSuppression N := by
  sorry
end

section
open LevelTwoWern
theorem six_observations (tip : ℕ → Fin 3) (h01 : tip 1 = tip 0)
    (h23 : tip 2 = tip 3) (h45 : tip 4 = tip 5) (d12 : tip 1 ≠ tip 2) (d14 : tip 1 ≠ tip 4) :
    ¬ ThreeStatePattern secondNet tip := by
  sorry
end

section
open LevelTwoWern
theorem three_states_separate :
    ThreeStatePattern firstNet separatingPattern ∧ ¬ ThreeStatePattern secondNet separatingPattern := by
  sorry
end

section
open LevelTwoWern
theorem paired_observations :
    ∃ tip : ℕ → ℕ, Supports firstNet (Finset.range 6) tip ∧
      ¬ Supports secondNet (Finset.range 6) tip := by
  sorry
end

section
open LevelTwoWern
theorem six_leaf_containment (N M : Network)
    (validN : Valid N) (validM : Valid M)
    (simpleN : SimpleSuppression N) (simpleM : SimpleSuppression M)
    (levelN : ExactLevelTwo N) (levelM : ExactLevelTwo M)
    (girthN : GirthSix N) (girthM : GirthSix M) (same : N.leaves = M.leaves)
    (size : N.leaves.card = 6) (quartets : ∀ a b c d, Displays M a b c d → Displays N a b c d) :
    UnrootedIso N M := by
  sorry
end

section
open LevelTwoWern
theorem six_leaf_quartets_determine_unrooted_graph (N M : Network)
    (validN : Valid N) (validM : Valid M)
    (simpleN : SimpleSuppression N) (simpleM : SimpleSuppression M)
    (levelN : ExactLevelTwo N) (levelM : ExactLevelTwo M)
    (girthN : GirthSix N) (girthM : GirthSix M) (same : N.leaves = M.leaves)
    (size : N.leaves.card = 6) (quartets : ∀ a b c d, Displays N a b c d ↔ Displays M a b c d) :
    UnrootedIso N M := by
  sorry
end

section
open LevelTwoWern
theorem two_support (S : Finset ℕ) (tip : ℕ → ℕ)
    (sub : S ⊆ firstNet.leaves) (few : (Repeated S tip).card ≤ 2) :
    Supports firstNet S tip ↔ Supports secondNet S tip := by
  sorry
end

section
open LevelTwoWern
theorem small_support (S : Finset ℕ) (tip : ℕ → ℕ)
    (sub : S ⊆ firstNet.leaves) (size : S.card ≤ 5) :
    Supports firstNet S tip ↔ Supports secondNet S tip := by
  sorry
end

section
open LevelTwoWern Matrix Filter Topology
theorem terminal_pattern (N : Network) (v : Valid N) (h : History) (b : TipPattern N) :
    observed N h (tipGains N b) = b :=
  by sorry
end

section
open LevelTwoWern Matrix Filter Topology
theorem channel_inverse {X : Type} [Fintype X] [DecidableEq X] (A : ℝ → Matrix X X ℝ)
    (hc : Continuous A) (h0 : A 0 = 1) (hs : ∀ d b, ∑ a, A d a b = 1)
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (hn : ∑ x, p x = 1) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∃ q : X → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧ A d *ᵥ q = p :=
  by sorry
end

section
open LevelTwoWern Matrix Filter Topology
theorem positive_channel {H : Type} [Fintype H] (N : Network) (v : Valid N) (route : H → History) (w : H → ℝ)
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (δ : ℝ) (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (b : TipPattern N) :
    (∑ a, binaryChannel N route w δ a b) = 1 ∧ ∀ a, 0 < binaryChannel N route w δ a b :=
  by sorry
end

section
open LevelTwoWern Matrix Filter Topology
theorem pooled_binary {H : Type} [Fintype H] (N : Network) (v : Valid N) (route : H → History) (w : H → ℝ)
    (hw : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (p : TipPattern N → ℝ)
    (hp : ∀ x, 0 < p x) (hn : ∑ x, p x = 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioo (0:ℝ) (1/2) ∧
      ∃ q : TipPattern N → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
        binaryChannel N route w δ *ᵥ q = p :=
  by sorry
end

section
open LevelTwoWern Matrix Filter Topology
theorem ambiguity_threshold (n : ℕ) :
    (∃ N M : Network, N.leaves.card = n ∧ N.leaves = M.leaves ∧
      Valid N ∧ Valid M ∧ SimpleSuppression N ∧ SimpleSuppression M ∧
      ExactLevelTwo N ∧ ExactLevelTwo M ∧ GirthSix N ∧ GirthSix M ∧
      ¬ UnrootedIso N M ∧
      ∀ a b c d, Displays M a b c d → Displays N a b c d) ↔ 7 ≤ n :=
  by sorry
end

end LevelTwoWernChallenge
