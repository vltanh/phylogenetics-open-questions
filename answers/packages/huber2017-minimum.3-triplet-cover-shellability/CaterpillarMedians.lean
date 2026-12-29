module
public import TreeMedians

@[expose] public noncomputable section
namespace TripletShelling
open TripletStability Finset

private theorem leaf_fewer (S : Finset ℕ) (i : ℕ) : ¬2 ≤ (S ∩ leaves (.leaf i)).card := by
  have hi := Finset.card_le_card (Finset.inter_subset_right (s₁:=S) (s₂:=leaves (.leaf i)))
  simp only [leaves,card_singleton] at hi ⊢; omega

private theorem spine_enough (i k a b c : ℕ) (bc : b < c) (ib : i ≤ b) (last : c ≤ i + k) :
    2 ≤ (({a,b,c}:Finset ℕ)  ∩  leaves (Caterpillar.spine i k)).card := by
  have sub : ({b,c}:Finset ℕ) ⊆ ({a,b,c}:Finset ℕ)  ∩  leaves (Caterpillar.spine i k) := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl  <;> simp [Caterpillar.mem_spine]  <;> omega
  simpa [bc.ne] using Finset.card_le_card sub

theorem spine_median (i k a b c : ℕ) (ab : a < b) (bc : b < c) (ib : i ≤ b) (last : c ≤ i + k) :
    locate (Caterpillar.spine i k) {a,b,c} = List.replicate (b-i) true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [Caterpillar.spine,locate,leaf_fewer,ite_false]
    by_cases eq : i=b
    · subst i
      have eq : ({a,b,c}:Finset ℕ)  ∩  leaves (Caterpillar.spine (b + 1) k) = {c} := by
        ext u
        simp only [mem_inter,mem_insert,mem_singleton,Caterpillar.mem_spine]
        omega
      simp [eq]
    · have low : i + 1 ≤ b := by omega
      have stop : c ≤ i + 1 + k := by omega
      rw [ite_eq_left (spine_enough _ _ _ _ _ bc low stop),locate_inter,ih _ low stop]
      rw [show b-i=(b-(i + 1)) + 1 by omega,List.replicate_succ]

/-- The actual median address of any sorted triple is indexed by its
middle leaf, including triples using an end cherry. -/
theorem sorted_median (m a b c : ℕ) (ab : a < b) (bc : b < c) (last : c ≤ m + 2) :
    locate (Caterpillar.tree m) {a,b,c} = List.replicate b true := by
  have first : 1 ≤ b := by omega
  have stop : c ≤ 1 + (m + 1) := by omega
  simp only [Caterpillar.tree,rooted,locate,leaf_fewer,ite_false,
    ite_eq_left (spine_enough _ _ _ _ _ bc first stop),locate_inter,
    spine_median _ _ _ _ _ ab bc first stop]
  conv_rhs => rw [show b=(b-1) + 1 by omega,List.replicate_succ]

end TripletShelling
