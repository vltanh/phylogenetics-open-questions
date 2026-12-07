module

public import SharedSelection.Defs

public section

open scoped BigOperators

namespace SharedSelection

def quartetA : RootedTopology 4 where
  clades := quartetTips ∪ quartetPairsA
  nonempty := by decide
  proper := by decide
  hasTip := by decide
  laminar := by decide
  binary := by decide

def quartetB : RootedTopology 4 where
  clades := quartetTips ∪ quartetPairsB
  nonempty := by decide
  proper := by decide
  hasTip := by decide
  laminar := by decide
  binary := by decide

theorem quartet_topologies_distinct : quartetA.clades ≠ quartetB.clades := by decide

private theorem sumA (f : Clade 4 → ℝ) :
    (∑ C ∈ quartetA.clades, f C) =
      f {0} + (f {1} + (f {2} + (f {3} + (f {0, 1} + f {2, 3})))) := by
  have he : quartetA.clades = {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}} := by decide
  rw [he]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]

private theorem sumB (f : Clade 4 → ℝ) :
    (∑ C ∈ quartetB.clades, f C) =
      f {0} + (f {1} + (f {2} + (f {3} + (f {0, 2} + f {1, 3})))) := by
  have he : quartetB.clades = {{0}, {1}, {2}, {3}, {0, 2}, {1, 3}} := by decide
  rw [he]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]

private theorem singleton_ne_two {j k : Fin 4} (h : j ≠ k) (i : Fin 4) :
    ({i} : Clade 4) ≠ {j, k} := by
  intro he
  have hj : j ∈ ({i} : Clade 4) := he.symm ▸ Finset.mem_insert_self _ _
  have hk : k ∈ ({i} : Clade 4) := he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact h ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hk).symm)

private theorem singleton_ne_pairA (i : Fin 4) :
    ¬ (({i} : Clade 4) = {0, 1} ∨ ({i} : Clade 4) = {2, 3}) := by
  simp only [singleton_ne_two (j := 0) (k := 1) (by decide) i,
    singleton_ne_two (j := 2) (k := 3) (by decide) i, or_self, not_false_eq_true]

private theorem singleton_ne_pairB (i : Fin 4) :
    ¬ (({i} : Clade 4) = {0, 2} ∨ ({i} : Clade 4) = {1, 3}) := by
  simp only [singleton_ne_two (j := 0) (k := 2) (by decide) i,
    singleton_ne_two (j := 1) (k := 3) (by decide) i, or_self, not_false_eq_true]

theorem quartet_collision (h a η : ℝ) (_ha : 0 < a) (_hah : a < h) (_hη : 0 < η) :
    ∃ (T U : RootedTopology 4),
      T.clades = quartetTips ∪ quartetPairsA ∧ U.clades = quartetTips ∪ quartetPairsB ∧
      ∃ (b b' : Lengths 4) (variance variance' : Fin 4 → ℝ),
        (∀ C ∈ T.clades, b C = if C ∈ quartetPairsA then a else h - a) ∧
        (∀ C ∈ U.clades, b' C = if C ∈ quartetPairsB then a else h - a) ∧
        (∀ g, variance g = if g = 0 ∨ g = 1 then η else η + a) ∧
        (∀ g, variance' g = if g = 0 ∨ g = 1 then η + a else η) ∧
        commonHeight T b h ∧ commonHeight U b' h ∧
        covariance T b quartetV variance = covariance U b' quartetV variance' := by
  refine ⟨quartetA, quartetB, rfl, rfl,
    (fun C => if C ∈ quartetPairsA then a else h - a),
    (fun C => if C ∈ quartetPairsB then a else h - a),
    (fun g => if g = 0 ∨ g = 1 then η else η + a),
    (fun g => if g = 0 ∨ g = 1 then η + a else η),
    (fun _ _ => rfl), (fun _ _ => rfl), (fun _ => rfl), (fun _ => rfl), ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [brownian, sumA, quartetPairsA, indicator] <;>
      simp only [singleton_ne_pairA, ite_false] <;> ring
  · intro i
    fin_cases i <;> norm_num [brownian, sumB, quartetPairsB, indicator] <;>
      simp only [singleton_ne_pairB, ite_false] <;> ring
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [covariance, brownian, environmental, Fin.sum_univ_four, quartetV, indicator,
        sumA, sumB, quartetPairsA, quartetPairsB] <;>
      (try simp only [singleton_ne_pairA, singleton_ne_pairB, ite_false]) <;> ring

theorem positive_quartet_collision (h a η : ℝ) (ha : 0 < a) (hah : a < h) (hη : 0 < η) :
    ∃ (T U : RootedTopology 4) (b b' : Lengths 4) (variance variance' : Fin 4 → ℝ),
      T.clades ≠ U.clades ∧ commonHeight T b h ∧ commonHeight U b' h ∧
      (∀ C ∈ T.clades, 0 < b C) ∧ (∀ C ∈ U.clades, 0 < b' C) ∧
      (∀ g, 0 < variance g) ∧ (∀ g, 0 < variance' g) ∧
      covariance T b quartetV variance = covariance U b' quartetV variance' := by
  obtain ⟨T, U, hT, hU, b, b', variance, variance', hb, hb', hv, hv', ht, hu, he⟩ :=
    quartet_collision h a η ha hah hη
  refine ⟨T, U, b, b', variance, variance', ?_, ht, hu, ?_, ?_, ?_, ?_, he⟩
  · rw [hT, hU]
    exact quartet_topologies_distinct
  · intro C hC
    rw [hb C hC]
    split <;> linarith
  · intro C hC
    rw [hb' C hC]
    split <;> linarith
  · intro g
    rw [hv g]
    split <;> linarith
  · intro g
    rw [hv' g]
    split <;> linarith

end SharedSelection
