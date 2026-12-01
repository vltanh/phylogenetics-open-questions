module
public import PendantKernel.SharpFive
@[expose] public section
namespace PendantKernel

def sharpMass (m i : Nat) : Nat := if i = 4 then m else 1

theorem sharpMass_prod (m : Nat) (q : Finset Nat) :
    (∏ i ∈ q, sharpMass m i) = if 4 ∈ q then m else 1 := by
  classical
  by_cases h4 : 4 ∈ q
  · rw [if_pos h4,Finset.prod_eq_single 4]
    · simp [sharpMass]
    · intro i hi hne
      simp [sharpMass,hne]
    · intro hn
      exact (hn h4).elim
  · rw [if_neg h4]
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ 4 := by intro h; subst i; exact h4 hi
    simp [sharpMass,hne]

theorem sharpPrivate_sum (T : Tree) : sharpPrivate T =
    ∑ q ∈ ((Finset.range 5).powersetCard 4).filter (fun q => 4 ∈ q),quartetError sharpFiveTable T q := by
  have hs : ((Finset.range 5).powersetCard 4).filter (fun q => 4 ∈ q) =
      ({{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}} : Finset (Finset Nat)) := by decide +kernel
  rw [hs]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [sharpPrivate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem sharpFive_lower (m : Nat) (T : Tree) (good : valid (Finset.range 5) T) :
    m ≤ score (Finset.range 5) sharpFiveTable T (sharpMass m) := by
  have lowerBound : 1 ≤ sharpPrivate T := sharpPrivate_certificate T (five_treeList_complete T good)
  calc
    m = m*1 := by omega
    _ ≤ m*sharpPrivate T := Nat.mul_le_mul_left m lowerBound
    _ = ∑ q ∈ ((Finset.range 5).powersetCard 4).filter (fun q => 4 ∈ q),
        if apart T q (sharpFiveTable q) then 0 else ∏ i ∈ q,sharpMass m i := by
      rw [sharpPrivate_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have h4 := (Finset.mem_filter.mp hq).2
      rw [sharpMass_prod m q,if_pos h4]
      unfold quartetError
      split <;> simp
    _ ≤ score (Finset.range 5) sharpFiveTable T (sharpMass m) := by
      unfold score
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)

def firstSharpTree : Tree :=
  .fork (.tip 0) (.fork (.fork (.tip 1) (.fork (.tip 2) (.tip 3))) (.tip 4))

theorem firstSharpTree_valid : valid (Finset.range 5) firstSharpTree := by
  unfold valid
  decide +kernel

theorem firstSharpTree_score (m : Nat) :
    score (Finset.range 5) sharpFiveTable firstSharpTree (sharpMass m) = m := by
  have hs : (Finset.range 5).powersetCard 4 =
      ({{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}} : Finset (Finset Nat)) := by decide +kernel
  have h0 : apart firstSharpTree {0,1,2,3} (sharpFiveTable {0,1,2,3}) = true := by decide +kernel
  have h1 : apart firstSharpTree {0,1,2,4} (sharpFiveTable {0,1,2,4}) = true := by decide +kernel
  have h2 : apart firstSharpTree {0,1,3,4} (sharpFiveTable {0,1,3,4}) = true := by decide +kernel
  have h3 : apart firstSharpTree {0,2,3,4} (sharpFiveTable {0,2,3,4}) = false := by decide +kernel
  have h4 : apart firstSharpTree {1,2,3,4} (sharpFiveTable {1,2,3,4}) = true := by decide +kernel
  unfold score
  rw [hs,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [sharpMass_prod]
  rw [h0,h1,h2,h3,h4]
  norm_num

theorem sharpFive_optimum (m : Nat) : optimum (Finset.range 5) sharpFiveTable (sharpMass m) = m := by
  apply Nat.le_antisymm
  · have h := optimum_le_score (Finset.range 5) sharpFiveTable (sharpMass m) firstSharpTree firstSharpTree_valid
    rwa [firstSharpTree_score] at h
  · exact le_optimum (Finset.range 5) sharpFiveTable (sharpMass m) (by decide) m (sharpFive_lower m)

end PendantKernel
