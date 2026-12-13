module

public import WernQuartets.Main

public section

open scoped BigOperators

namespace WernQuartetsChallenge

open WernQuartets

/-- Lemma 1, the local support on four leaves distinguished by their bottom ports. -/
theorem support_description {ell : ℕ} (h : 6 ≤ ell) (q : Quartet ell) :
    (∀ x i j k : Fin ell, x.val < 2 → 2 ≤ i.val → i < j → j < k →
      SameLeaves q x i j k →
      (q ∈ cycleSupport ell ↔ Split q x i j k ∨ Split q i j k x)) ∧
    (∀ a b i j : Fin ell, a.val = 0 → b.val = 1 → 2 ≤ i.val → i < j →
      SameLeaves q a b i j →
      (q ∈ cycleSupport ell ↔ Split q a i j b ∨ Split q a b i j)) ∧
    (∀ i j k l : Fin ell, 2 ≤ i.val → i < j → j < k → k < l →
      SameLeaves q i j k l → (q ∈ cycleSupport ell ↔ Split q i j k l)) :=
  WernQuartets.support_description h q

/-- Theorem 2, local choices parameterize maximum-support trees without duplicates. -/
theorem local_maximizers {ell : ℕ} (h : 6 ≤ ell) :
    Function.Injective (placementProfile (ell := ell)) ∧
      Set.range (placementProfile (ell := ell)) = fits ell (cycleSupport ell) ∧
      Set.ncard (fits ell (cycleSupport ell)) = Nat.choose (ell-1) 2 - 1 :=
  WernQuartets.local_maximizers h

/-- Theorem 3, the maximum-score trees are exactly the independent local resolutions. -/
theorem global_maximizers {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    Function.Injective (planProfile S) ∧
      Set.range (planProfile S) = maximizers n (networkSupport S) ∧
      (∀ T ∈ maximizers n (networkSupport S), quartetSupport (networkSupport S) T =
        Nat.choose n 4) ∧
      Set.ncard (maximizers n (networkSupport S)) =
        ∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) :=
  WernQuartets.global_maximizers hn S

/-- Theorem 4, the central cherry is optimal and cannot be obtained by any cycle-edge deletion. -/
theorem six_cycle_obstruction :
    ∃ p : Placement 6, p.leftGap = 2 ∧ p.rightGap = 2 ∧ p.cherry = true ∧
      placementProfile p ∈ maximizers 6 (cycleSupport 6) ∧
      ∀ cut : Fin 6, placementProfile p ≠ edgeDeletedCycleProfile cut :=
  WernQuartets.six_cycle_obstruction

/-- Theorem 4, uniform ties on completed six-cycle support select the genetic tree with chance one ninth. -/
theorem six_cycle_uniform :
    uniformSuccess (cycleSupport 6) (caterpillar geneticRank) = (1 : ℚ) / 9 :=
  WernQuartets.six_cycle_uniform

/-- Theorem 5, the opposite extreme attachments uniquely recover the genetic profile. -/
theorem select_genetic {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    ∃! plan : (c : Fin S.count) → Placement (S.size c),
      (∀ c, mostSeparated (plan c)) ∧ planProfile S plan = geneticProfile S :=
  WernQuartets.select_genetic hn S

/-- Theorem 6, exact pass witnesses for the published QFM run on six-cycle support.
The initialization, terminal three-taxon cases and gluing are specified in the manuscript. -/
theorem qfm_pass_witness :
    let X : Finset FmTaxon := {0,1,2,3,4,5}
    let Y : Finset FmTaxon := {0,1,2,3,6}
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    validPass X Q {1,2} ∅ [0,3,1,4,2,5] ∧
    improvingPrefix Q {1,2} [0,3,1,4,2,5] 2 ∧
    validPass X Q {0,1,2,3} ∅ [1,0,4,5,2,3] ∧
    stationaryPass Q {0,1,2,3} [1,0,4,5,2,3] ∧
    validPass Y R {0,6} ∅ [1,0,3,6,2] ∧
    improvingPrefix R {0,6} [1,0,3,6,2] 1 ∧
    validPass Y R {0,1,6} ∅ [0,3,1,2,6] ∧
    stationaryPass R {0,1,6} [0,3,1,2,6] ∧
    validPass {0,1,6,7} U {0,1} ∅ [] :=
  WernQuartets.qfm_pass_witness

/-- An interior cut misses a required ordinary quartet, except possibly the
middle cut of a six-cycle. The cut index is the first surviving genetic rank. -/
theorem interior_cut_excluded {n : ℕ} (hn : 6 ≤ n) (cut : Fin n)
    (hlo : 2 ≤ cut.val) (hhi : cut.val ≤ n - 2) (hne : n ≠ 6 ∨ cut.val ≠ 3) :
    ¬ edgeDeletedCycleProfile cut ⊆ cycleSupport n :=
  WernQuartets.interior_cut_excluded hn cut hlo hhi hne

/-- No interior bottom cherry is obtainable by deleting an unmarked cycle edge. -/
theorem interior_cherry_obstruction {n : ℕ} (p : Placement n)
    (hc : p.cherry = true) (hl : 2 ≤ p.leftGap) (hr : p.leftGap ≤ n - 4)
    (cut : Fin n) : placementProfile p ≠ edgeDeletedCycleProfile cut :=
  WernQuartets.interior_cherry_obstruction p hc hl hr cut

end WernQuartetsChallenge
