module

public import RareRoute.Model

@[expose] public section

/-! Explicit metric displayed-tree contraction for the rare-route ladder.
Lengths are positive integer multiples of a common coalescent length.
The quotient removes only the arbitrary order of the two children. -/

namespace RareRoute

namespace MTree

theorem cherryBase_same : Same (cherryBase false) (cherryBase true) := by
  exact Same.swap 2 2 (leaf 0) (leaf 1)

theorem base_common (k source : ℕ) (h : source ≠ 0) :
    Same (base false k source) (base true k source) := by
  unfold base
  simp only [h, ↓reduceIte]
  split_ifs
  · exact Same.node 1 1 cherryBase_same (Same.refl _)
  · exact Same.node 1 2 cherryBase_same (Same.refl _)

theorem grow_same (k source j : ℕ) {s t : MTree} (h : Same s t) :
    Same (grow k source j s) (grow k source j t) := by
  induction j with
  | zero => exact h
  | succ j ih =>
      exact Same.node 1 _ ih (Same.refl _)

theorem emitted_common (k source : ℕ) (h : source ≠ 0) :
    emitted false k source = emitted true k source := by
  apply Quotient.sound
  exact grow_same k source k (base_common k source h)

/-- Leaf labels are 0=a, 1=b, 2=c, 3=x, and j+3=z_j. -/
theorem base_not_leaf (second : Bool) (k source : ℕ) :
    leafLabel (base second k source) = none := by
  unfold base
  split_ifs <;> rfl

theorem grow_not_leaf (k source j : ℕ) {t : MTree} (h : leafLabel t = none) :
    leafLabel (grow k source j t) = none := by
  cases j with
  | zero => exact h
  | succ => rfl

theorem pair_zero_three_ne_side (j : ℕ) :
    ({0,3} : Finset ℕ) ≠ {j+4,3} := by
  intro h
  have : 0 ∈ ({j+4,3} : Finset ℕ) := by rw [←h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem pair_one_three_ne_side (j : ℕ) :
    ({1,3} : Finset ℕ) ≠ {j+4,3} := by
  intro h
  have : 1 ∈ ({j+4,3} : Finset ℕ) := by rw [←h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem grow_pair (k source j : ℕ) {t : MTree} (ht : leafLabel t = none)
    (a : ℕ) (ha : a = 0 ∨ a = 1) :
    ({a,3} ∈ cherries (grow k source j t)) ↔ ({a,3} ∈ cherries t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hn := grow_not_leaf k source j ht
      have hpair : ({a,3} : Finset ℕ) ≠ {j+4,3} := by
        rcases ha with rfl | rfl
        · exact pair_zero_three_ne_side j
        · exact pair_one_three_ne_side j
      simp only [grow, cherries, topPair, hn]
      split_ifs <;> simp [cherries, topPair, leafLabel, hpair, ih]

theorem emitted_ax (second : Bool) (k source : ℕ) :
    ({0,3} ∈ displayCherries (emitted second k source)) ↔
      second = false ∧ source = 0 := by
  change ({0,3} ∈ cherries (grow k source k (base second k source))) ↔ _
  rw [grow_pair k source k (base_not_leaf second k source) 0 (Or.inl rfl)]
  cases second <;> by_cases h0 : source = 0 <;> by_cases h1 : source = 1 <;>
    simp [base, cherryBase, specialLabel, otherLabel, cherries, topPair, leafLabel, h0, h1] <;> decide

theorem emitted_bx (second : Bool) (k source : ℕ) :
    ({1,3} ∈ displayCherries (emitted second k source)) ↔
      second = true ∧ source = 0 := by
  change ({1,3} ∈ cherries (grow k source k (base second k source))) ↔ _
  rw [grow_pair k source k (base_not_leaf second k source) 1 (Or.inr rfl)]
  cases second <;> by_cases h0 : source = 0 <;> by_cases h1 : source = 1 <;>
    simp [base, cherryBase, specialLabel, otherLabel, cherries, topPair, leafLabel, h0, h1] <;> decide

theorem emitted_rare_distinct (k : ℕ) : emitted false k 0 ≠ emitted true k 0 := by
  intro h
  have hx : ({0,3} : Finset ℕ) ∈ displayCherries (emitted false k 0) :=
    (emitted_ax false k 0).2 ⟨rfl,rfl⟩
  rw [h] at hx
  exact Bool.noConfusion ((emitted_ax true k 0).1 hx).1

end MTree
end RareRoute
