import GallCoverage.Model

open scoped BigOperators

namespace GallCoverageDraft

theorem last_pair_swap_invisible {X : Type*} [DecidableEq X]
    («prefix» other : List X) (h x y : X) (selected : Finset X)
    (distinct : (h :: («prefix» ++ [x,y] ++ other)).Nodup)
    (missing : ¬ (h ∈ selected ∧ x ∈ selected ∧ y ∈ selected)) :
    observeGall ⟨h, «prefix» ++ [x,y], other⟩ selected =
      observeGall ⟨h, «prefix» ++ [y,x], other⟩ selected := by
  sorry

theorem fixed_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (h : X) (hTaxon : h ∈ taxa) (large : 3 ≤ taxa.card)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa) :
    tripleCovers taxa family (fun a b c => h = a ∨ h = b ∨ h = c) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        a.hybrid = h → b.hybrid = h →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  sorry

theorem unknown_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (large : 3 ≤ taxa.card)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa) :
    tripleCovers taxa family (fun _ _ _ => True) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  sorry

theorem trinet_encoding_transfers_to_selected_subnetworks
    {X N : Type*} [DecidableEq X]
    (taxa : Finset X) (observe : N → Finset X → N)
    (composes : ∀ g A Y, A ⊆ Y → Y ⊆ taxa → observe (observe g Y) A = observe g A)
    (encodes : ∀ g h, (∀ A ⊆ taxa, A.card = 3 → observe g A = observe h A) → g = h)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (cover : tripleCovers taxa family (fun _ _ _ => True)) :
    ∀ g h, (∀ Y ∈ family, observe g Y = observe h Y) → g = h := by
  sorry

theorem triple_color_matching {F : Type*} [Field F]
    (a b c x y : F) (sameSum : a+b+c = a+x+y)
    (samePairs : a*b+a*c+b*c = a*x+a*y+x*y) :
    (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
  sorry

theorem partition_triple_bound {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (groups : List (Finset X))
    (partition : partitionsTaxa taxa s groups) :
    (groups.map (fun b => b.card.choose 3)).sum ≤
      (taxa.card / s) * s.choose 3 + (taxa.card % s).choose 3 := by
  sorry

theorem quadratic_capacity_schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (within : s ≤ taxa.card) :
    ∃ runs : List (List (Finset X)),
      runs.length ≤ 16 * ((taxa.card + (s/3) - 1)/(s/3))^2 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      tripleCovers taxa (runs.flatten.toFinset) (fun _ _ _ => True) := by
  sorry

theorem prescribed_prefix_pack (capacity x y z : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (total : x+y+z ≤ capacity) :
    x ≤ capacity ∧ y ≤ capacity-x ∧ z ≤ capacity-x-y := by
  sorry

end GallCoverageDraft
