import GallCoverage.Model

open scoped BigOperators

namespace GallCoverageDraft

private theorem suffix_swap {X : Type*} [DecidableEq X] (x y : X) (xs : List X) :
    suffixClusters (xs ++ [x, y]) = suffixClusters (xs ++ [y, x]) := by
  have step (a : X) (s : List X) (hs : s ≠ []) :
      suffixClusters (a :: s) = insert ((a :: s).toFinset) (suffixClusters s) := by
    cases s <;> simp_all [suffixClusters]
  induction xs with
  | nil =>
    simp [suffixClusters]
    ext a
    simp [or_comm]
  | cons a xs ih =>
    rw [List.cons_append, List.cons_append, step _ _ (by simp), step _ _ (by simp), ih]
    simp [Finset.insert_comm x y]

theorem last_pair_swap_invisible {X : Type*} [DecidableEq X]
    (initial other : List X) (h x y : X) (selected : Finset X)
    (missing : ¬ (h ∈ selected ∧ x ∈ selected ∧ y ∈ selected)) :
    observeGall ⟨h, initial ++ [x,y], other⟩ selected =
      observeGall ⟨h, initial ++ [y,x], other⟩ selected := by
  by_cases hx : x ∈ selected
  · by_cases hy : y ∈ selected
    · have hh : h ∉ selected := fun hh => missing ⟨hh, hx, hy⟩
      simp [observeGall, hh, List.filter_append, hx, hy, suffix_swap x y]
    · simp [observeGall, List.filter_append, hx, hy]
  · by_cases hy : y ∈ selected <;> simp [observeGall, List.filter_append, hx, hy]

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
  intro g h hobs
  apply encodes g h
  intro A hA hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨Y, hy, ha, hb, hc⟩ := cover a (hA (by simp)) b (hA (by simp)) c (hA (by simp))
    hab hac hbc trivial
  have hsub : ({a, b, c} : Finset X) ⊆ Y := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  rw [← composes g _ _ hsub (inside Y hy), ← composes h _ _ hsub (inside Y hy), hobs Y hy]

theorem triple_color_matching {F : Type*} [Field F]
    (a b c x y : F) (sameSum : a+b+c = a+x+y)
    (samePairs : a*b+a*c+b*c = a*x+a*y+x*y) :
    (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
  have hz : (b-x)*(b-y) = 0 := by
    linear_combination (a+b) * sameSum - samePairs
  rcases mul_eq_zero.mp hz with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination sameSum - h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linear_combination sameSum - h⟩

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
    (hy : 0 < y) (hz : 0 < z) (total : x+y+z ≤ capacity) :
    x ≤ capacity ∧ y ≤ capacity-x ∧ z ≤ capacity-x-y := by
  omega

end GallCoverageDraft
