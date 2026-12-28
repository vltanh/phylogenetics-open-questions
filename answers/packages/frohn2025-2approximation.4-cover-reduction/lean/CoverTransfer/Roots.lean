module

public import CoverTransfer.Lineages
public import CoverTransfer.Exact

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem fullLight {S : Type} (T : Clade S) (a b : S) :
    smallBill T (some a) (some b) =
    if (observed T).card ≤ 2 then price T a b else 0 := by
  unfold smallBill
  split
  · rename_i small
    rw [twoStatePrice _ a b small]
    have h : observed T \ {a,b} = (observed T).filter fun s => ¬(s = a ∨ s = b) := by
      ext i
      simp
    rw [h,card_filter]
    apply sum_congr rfl
    intro i _
    rw [fullBase,among]
    split <;> simp_all
  rfl

private theorem lightPartial {S : Type} (T : Clade S) (p q : Option S)
    (a b : S) (l : ∀ s, p = some s → a = s) (r : ∀ s, q = some s → b = s) :
    smallBill T (some a) (some b) ≤ smallBill T p q := by
  unfold smallBill
  split
  · apply sum_le_sum
    intro s _
    rw [fullBase,among]
    split
    · exact Nat.zero_le _
    rename_i h
    have u : p ≠ some s := fun t => h (Or.inl (l s t).symm)
    have v : q ≠ some s := fun t => h (Or.inr (r s t).symm)
    simp [baseClause,flag,u,v]
  exact le_rfl

theorem simplifyPartial {V J S : Type} [Fintype V] [Fintype J] [Fintype S] [Nonempty S]
    (N : DAG V Empty S) (G : LowerTrees V J S) (upper : ordinaryUpper N G)
    (p : V → Option S) (fixed : fixedIndicators N p) :
    ∃ x, matchesTips N x ∧ (∀ v s, p v = some s → x v = s) ∧
        lightScore G x ≤ lightFormula N G p := by
  obtain ⟨x,h⟩ := completeIndicators N Empty.elim p
  refine ⟨x,fun v s e => h.1 v s (fixed v s e),h.1,?_⟩
  rw [lightScore,upper,lightFormula]
  exact Nat.add_le_add (sum_le_sum fun v _ => edgeBound N _ p x h v)
    (sum_le_sum fun j _ => lightPartial _ _ _ _ _ (h.1 _) (h.1 _))

theorem simplifyFull {V J S : Type} [Fintype V] [Fintype J] [Fintype S]
    (N : DAG V Empty S) (G : LowerTrees V J S) (upper : ordinaryUpper N G)
    (x : V → S) : lightFormula N G (full x) = lightScore G x := by
  simp only [lightFormula,lightScore,upper x,edgeFull]
  rfl

theorem limitComplex {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x : V → S) :
    lightScore G x + (complexTrees G).card ≤ parental G x := by
  rw [lightScore,complexTrees,card_filter,add_assoc,← sum_add_distrib,parental]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  rw [fullLight]
  split
  · rename_i h
    simp [not_lt.mpr h]
  rename_i h
  let a := x (G.first j)
  let b := x (G.second j)
  have hh : 2 < (observed (G.tree j)).card := Nat.lt_of_not_ge h
  rw [ite_eq_left hh,zero_add]
  refine le_trans ?_ (priceLower _ a b)
  have u : ({a,b} : Finset S).card ≤ 2 := by
    simpa using (card_insert_le a ({b} : Finset S))
  have low : (({a,b} : Finset S) ∩ observed (G.tree j)).card ≤ 2 :=
    (card_le_card inter_subset_left).trans u
  rw [card_sdiff]
  omega

theorem keepParents {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x y : V → S)
    (fixed : sameParents G x y) : parental G x + lightScore G y = parental G y + lightScore G x := by
  have eq (j : J) :
      price (G.tree j) (x (G.first j)) (x (G.second j)) +
        smallBill (G.tree j) (some (y (G.first j))) (some (y (G.second j))) =
      price (G.tree j) (y (G.first j)) (y (G.second j)) +
        smallBill (G.tree j) (some (x (G.first j))) (some (x (G.second j))) := by
    rw [fullLight,fullLight]
    split
    · omega
    rename_i h
    obtain ⟨a,b⟩ := fixed j (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge h⟩)
    rw [a,b]
  have m := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  rw [sum_add_distrib,sum_add_distrib] at m
  unfold parental lightScore
  omega

theorem compareParents {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x y : V → S) :
    parental G y + lightScore G x ≤ parental G x + lightScore G y + 2 * (complexTrees G).card := by
  have row (j : J) :
      price (G.tree j) (y (G.first j)) (y (G.second j)) +
        smallBill (G.tree j) (some (x (G.first j))) (some (x (G.second j))) ≤
      price (G.tree j) (x (G.first j)) (x (G.second j)) +
        smallBill (G.tree j) (some (y (G.first j))) (some (y (G.second j))) +
          2 * (if 2 < (observed (G.tree j)).card then 1 else 0) := by
    rw [fullLight,fullLight]
    split
    · omega
    rename_i h
    simp only [ite_eq_left (Nat.lt_of_not_ge h),add_zero,mul_one]
    exact newParents _ _ _ _ _
  have m := sum_le_sum (s := univ) (fun j _ => row j)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at m
  rw [complexTrees,card_filter]
  unfold parental lightScore
  omega

theorem parentalRatio {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x y : V → S)
    (C : ℝ) (base : 3 ≤ C) (algorithm : (lightScore G y : ℝ) ≤ C * lightScore G x) :
    (parental G y : ℝ) ≤ C * parental G x := by
  have a : (lightScore G x : ℝ) + (complexTrees G).card ≤ parental G x := by
    exact_mod_cast limitComplex G x
  have b : (parental G y : ℝ) + lightScore G x ≤
      (parental G x : ℝ) + lightScore G y + 2 * (complexTrees G).card := by
    exact_mod_cast compareParents G x y
  have c : 0 ≤ (parental G x : ℝ) - lightScore G x := by
    linarith [Nat.cast_nonneg (α := ℝ) (complexTrees G).card]
  linarith [mul_nonneg (sub_nonneg.mpr base) c]

end
end CoverTransfer
