module

public import FixedTreeParsimony

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimonyChallenge

open FixedTreeParsimony
open Finset
open scoped BigOperators Classical

theorem temporal_graft {n : ℕ} (hn : 2 ≤ n) (target : FixedTreeParsimony.Tree) (ht : onTaxa target n) :
    ∃ g : Augmentation, g.valid (paddedCaterpillar n) (n - 1) ∧
      g.transfers.card = n - 1 ∧ g.isSwitching g.takeTransfers ∧
      Subdivision (addDummyBackbone n target) g.vertices
        g.takeTransfers g.root g.labels := by
  exact FixedTreeParsimony.temporal_graft hn target ht

theorem single_block_reduction {n : ℕ} (hn : 2 ≤ n)
    (data : FixedTreeParsimony.Alignment) (threshold : ℕ) :
    TreeDecision n data threshold ↔
      AugmentationDecision (paddedCaterpillar n) (n - 1) (pad n data) threshold := by
  exact FixedTreeParsimony.single_block_reduction hn data threshold

theorem three_component_cost (left right moved : Bool → ℕ) (threshold : ℕ) :
    threeComponentCost left right moved ≤ threshold ↔
    ∃ b x y z : Bool,
      left x + right y + moved z +
      (if x = b then 0 else 1) + (if y = b then 0 else 1) +
      (if z = b then 0 else 1) ≤ threshold := by
  exact FixedTreeParsimony.three_component_cost left right moved threshold

theorem wiring_screen {T : FixedTreeParsimony.Tree} {B : ℕ} (g : Augmentation)
    (hg : g.relaxed T B) :
    ∃ D : FixedTreeParsimony.Edge → Bool, count T (mass D) ≤ B ∧ ∀ c m, Feasible g c m →
      ∃ σ, Match T c σ ∧ count T (debit D σ) ≤ m := by
  exact FixedTreeParsimony.wiring_screen g hg

theorem encoding_size (n : ℕ) (E : FixedTreeParsimony.Edges) :
    onTaxa (Cut.base n) (6*n+1) ∧
    (Cut.data n E).length = n * Cut.weight n E + 2 * E.length := by
  exact FixedTreeParsimony.encoding_size n E

theorem cut_certificate (n : ℕ) (E : FixedTreeParsimony.Edges) (f : FixedTreeParsimony.Site) :
    ∃ g : Augmentation, g.valid (Cut.base n) n ∧ g.pendant ∧ g.transfers.card = n ∧
      g.isSwitching g.takeTransfers ∧ ∃ m, m + Cut.cutSize E f ≤ Cut.cap n E ∧
        FitsBlock g.takeTransfers g.vertices g.labels (Cut.data n E) m := by
  exact FixedTreeParsimony.cut_certificate n E f

theorem cut_floor {n : ℕ} (E : FixedTreeParsimony.Edges) (hE : Cut.inside n E) (g : Augmentation)
    (hg : g.relaxed (Cut.base n) n) (fee : FixedTreeParsimony.Site → ℕ)
    (hf : ∀ c, Feasible g c (fee c)) :
    ∃ f : FixedTreeParsimony.Site, Cut.cap n E ≤ ((Cut.data n E).map fee).sum + Cut.cutSize E f := by
  exact FixedTreeParsimony.cut_floor E hE g hg fee hf

theorem partition_cut {n : ℕ} (E : FixedTreeParsimony.Edges) (hE : Cut.inside n E)
    (k : ℕ) (hk : k ≤ E.length) (A : Augmentation → Prop)
    (narrow : ∀ g : Augmentation, g.valid (Cut.base n) n → g.pendant → A g)
    (wide : ∀ g, A g → g.relaxed (Cut.base n) n)
    (R : Fin (Cut.data n E).length → Fin (Cut.data n E).length → Prop) :
    (∃ f : FixedTreeParsimony.Site, k ≤ Cut.cutSize E f) ↔
      ChoiceDecision A (Cut.data n E) (Cut.cap n E - k) R := by
  exact FixedTreeParsimony.partition_cut E hE k hk A narrow wide R

theorem fixed_tree_cut {n : ℕ} (E : FixedTreeParsimony.Edges) (hE : Cut.inside n E)
    (k : ℕ) (hk : k ≤ E.length) :
    ((∃ f : FixedTreeParsimony.Site, k ≤ Cut.cutSize E f) ↔
      PartitionDecision (Cut.base n) n (Cut.data n E) (Cut.cap n E - k) Eq) ∧
    ((∃ f : FixedTreeParsimony.Site, k ≤ Cut.cutSize E f) ↔
      AugmentationDecision (Cut.base n) n (Cut.data n E) (Cut.cap n E - k)) := by
  exact FixedTreeParsimony.fixed_tree_cut E hE k hk

theorem distinct_cut {n : ℕ} (hn : 0 < n) (E : FixedTreeParsimony.Edges) (hE : Cut.inside n E)
    (k : ℕ) (hk : k ≤ E.length) (A : Augmentation → Prop)
    (narrow : ∀ g : Augmentation, g.valid (Cut.base n) n → g.pendant → A g)
    (wide : ∀ g, A g → g.relaxed (Cut.base n) n)
    (R : Fin (Cut.separated n E).length → Fin (Cut.separated n E).length → Prop) :
    (∀ x < 6*n+1, ∀ y < 6*n+1, x ≠ y → ∃ c ∈ Cut.separated n E, c x ≠ c y) ∧
    ((∃ f : FixedTreeParsimony.Site, k ≤ Cut.cutSize E f) ↔
      ChoiceDecision A (Cut.separated n E) (Cut.cap n E - k + (6*n+1)) R) := by
  exact FixedTreeParsimony.distinct_cut hn E hE k hk A narrow wide R

theorem clock_bands {α : Type} (S : Finset α) (eq lt : α → α → Prop) (N : ℕ)
    (depth : α → ℕ) (hd : ∀ v, depth v ≤ N) (ha : ∀ u v, lt u v → depth u < depth v)
    (hp : ∀ u v, eq u v → u ∈ S ∨ v ∈ S) :
    (∃ τ, clockCompatible τ eq lt) ↔ ∃ b, bandsCompatible S b eq lt := by
  exact FixedTreeParsimony.clock_bands S eq lt N depth hd ha hp

theorem arc_factorization (T : FixedTreeParsimony.Tree) (B : ℕ) (data : FixedTreeParsimony.Alignment) (k : ℕ)
    (R : Fin data.length → Fin data.length → Prop) :
    PartitionDecision T B data k R ↔
    ∃ g : Augmentation, g.valid T B ∧ ArcDecision g data k R := by
  exact FixedTreeParsimony.arc_factorization T B data k R

theorem message_minimum (blocks : List (Finset ℕ)) (plain : ℕ → ℕ)
    (Q : ℕ → FixedTreeParsimony.Profile) (k : ℕ) :
    partitionBill blocks plain Q ≤ k ↔
      ∃ fee : Finset ℕ → ℕ, (∀ I, recordBill I plain Q (fee I)) ∧
        (blocks.map fee).sum ≤ k := by
  exact FixedTreeParsimony.message_minimum blocks plain Q k

theorem one_transfer_switchings {T : FixedTreeParsimony.Tree} (g : Augmentation)
    (hg : g.valid T 1) (a : Finset Arc) :
    g.isSwitching a ↔ a = g.vertical ∨ a = g.takeTransfers := by
  exact FixedTreeParsimony.one_transfer_switchings g hg a

theorem quadratic_budget (T : FixedTreeParsimony.Tree) (B : ℕ) (g : Augmentation)
    (hg : g.valid T B) (hr : g.reduced) :
    g.transfers.card ≤ ((leafLabels T).length - 1) * (2 * ((leafLabels T).length - 1)) := by
  exact FixedTreeParsimony.quadratic_budget T B g hg hr

end FixedTreeParsimonyChallenge
