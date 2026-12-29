module

public import CoverTransfer.Roots
public import CoverTransfer.Simplex

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem optionSize (r : ℕ) (high : 2 < r) : r + 1 ≤ 4 ^ (r - 2) := by
  have h (t : ℕ) : t + 4 ≤ 4 ^ (t + 1) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ]
      omega
  convert h (r-3) using 1
  · omega
  rw [show r - 2 = r - 3 + 1 by omega]

theorem menuBound {V J S : Type} [Fintype J] (G : LowerTrees V J S)
    (x : V → S) : menuWeight G ≤ 16 ^ parental G x := by
  let fee (j : J) := price (G.tree j) (x (G.first j)) (x (G.second j))
  have row (j : J) (m : j ∈ complexTrees G) :
      ((observed (G.tree j)).card + 1)^2 ≤ 16 ^ fee j := by
    let a := x (G.first j)
    let b := x (G.second j)
    let D := observed (G.tree j)
    have u : ({a,b} : Finset S).card ≤ 2 := by
      simpa using (card_insert_le a ({b} : Finset S))
    have low : (({a,b} : Finset S) ∩ D).card ≤ 2 :=
      (card_le_card inter_subset_left).trans u
    have bound : D.card - 2 ≤ fee j := by
      refine le_trans ?_ (priceLower _ a b)
      rw [card_sdiff]
      exact Nat.sub_le_sub_left low _
    have size := optionSize D.card (mem_filter.mp m).2
    have hi := Nat.pow_le_pow_left size 2
    rw [← pow_mul,mul_comm, pow_mul] at hi
    exact hi.trans (Nat.pow_le_pow_right (by decide) bound)
  have partialSum : ∑ j ∈ complexTrees G, fee j ≤ parental G x :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
      (Nat.le_add_left _ _)
  have h := prod_le_prod row
  rw [prod_pow_eq_pow_sum] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) partialSum)

theorem parentalProjection {V J S : Type} [Fintype J] (G : LowerTrees V J S)
    (x y : V → S) (compatible : preserveLarge G x y)
    (low : lightScore G y ≤ lightScore G x) : parental G y ≤ parental G x := by
  have eq (j : J) :
      price (G.tree j) (y (G.first j)) (y (G.second j)) +
        smallBill (G.tree j) (some (x (G.first j))) (some (x (G.second j))) ≤
      price (G.tree j) (x (G.first j)) (x (G.second j)) +
        smallBill (G.tree j) (some (y (G.first j))) (some (y (G.second j))) := by
    rw [fullLight,fullLight]
    split
    · omega
    rename_i h
    obtain ⟨a,b⟩ := compatible j (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge h⟩)
    exact Nat.add_le_add_right (parentSupport _ _ _ _ _ a b) 0
  have m := sum_le_sum (s := univ) (fun j _ => eq j)
  rw [sum_add_distrib,sum_add_distrib] at m
  unfold lightScore at low
  unfold parental
  omega

theorem parentalBranch {V J S : Type} [Fintype V] [Fintype J] [Fintype S] [Nonempty S]
    (N : DAG V Empty S) (G : LowerTrees V J S) (upper : ordinaryUpper N G)
    (x : V → S) (k : ℕ) (h : parental G x ≤ k) :
    menuWeight G ≤ 16 ^ k ∧ lightFormula N G (full x) ≤ k ∧
      ∀ p, fixedIndicators N p →
        (∀ j ∈ complexTrees G, ∀ v ∈ ({G.first j,G.second j} : Finset V),
          x v ∈ observed (G.tree j) → p v = some (x v)) →
        lightFormula N G p ≤ lightFormula N G (full x) →
        ∃ y, matchesTips N y ∧ parental G y ≤ k := by
  refine ⟨(menuBound G x).trans (Nat.pow_le_pow_right (by decide) h),?_,?_⟩
  · rw [simplifyFull N G upper]
    have low := limitComplex G x
    omega
  intro p fixed pins cheap
  obtain ⟨y,legal,agree,light⟩ := simplifyPartial N G upper p fixed
  rw [simplifyFull N G upper] at cheap
  refine ⟨y,legal,(parentalProjection G x y ?_ (light.trans cheap)).trans h⟩
  intro j hj
  exact ⟨fun seen => agree _ _ (pins j hj _ (by simp) seen),
    fun seen => agree _ _ (pins j hj _ (by simp) seen)⟩

end
end CoverTransfer
