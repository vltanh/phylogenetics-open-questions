module

public import FixedTierMixing.Bijection

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {k i p : ℕ} {A : ArcBag}

lemma branch_count (k x : ℕ) :
    (branches k).count x = if x = 0 then 1 else if 0 < x ∧ x ≤ 2*k ∧ x % 2 = 0 then 2 else 0 := by
  induction k with
  | zero => rw [branches,Multiset.count_singleton]; split_ifs <;> omega
  | succ k ih =>
    rw [branches,Multiset.count_add,Multiset.count_add,ih,Multiset.count_singleton]
    split_ifs <;> omega

lemma roster_count (k x : ℕ) :
    (roster k).count x = if 1 ≤ x ∧ x ≤ 2*k+1 then 1 else 0 := by
  induction k with
  | zero =>
    rw [roster,Multiset.count_singleton]
    split_ifs <;> omega
  | succ k ih =>
    simp only [roster,Multiset.count_add,ih,Multiset.count_singleton]
    split_ifs <;> omega

lemma relabel_counts (σ : Equiv.Perm ℕ) (M : Multiset ℕ) (v : ℕ) :
    (M.map σ).count (σ v) = M.count v := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih => simp only [Multiset.map_cons,Multiset.count_cons,σ.injective.eq_iff,ih]

lemma stable_count (M : Multiset ℕ) (p q : ℕ) (eq : M.count p = M.count q) :
    M.map (Equiv.swap p q) = M := by
  refine Multiset.ext.mpr fun x => ?_
  obtain ⟨z,rfl⟩ := (Equiv.swap p q).surjective x
  rw [relabel_counts]
  by_cases h : z = p
  · simpa [h] using eq
  by_cases l : z = q
  · simpa [l] using eq.symm
  rw [Equiv.swap_apply_of_ne_of_ne h l]

lemma relabel_path (σ : Equiv.Perm ℕ) {x y : ℕ} (path : Directed A x y) :
    Directed (rename σ A) (σ x) (σ y) := by
  induction path with
  | refl => exact .refl _
  | next _ last ih => exact .next ih (rename_edge σ last)

lemma exchange_split (tree : TreeOn (roster (k+1)) (branches (k+1)) A)
    (positive : 0 < p) (upper : p ≤ 2*k+2) (even : p % 2 = 0) :
    TreeOn (roster (k+1)) (branches (k+1)) (rename (Equiv.swap p (2*k+2)) A) := by
  let σ := Equiv.swap p (2*k+2)
  have h₀ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h : (roster (k+1)).map σ = roster (k+1) := by
    apply stable_count
    rw [roster_count,roster_count]
    split_ifs <;> omega
  have t : (branches (k+1)).map σ = branches (k+1) := by
    apply stable_count
    have he : 0 < p ∧ p ≤ 2*(k+1) ∧ p % 2 = 0 := ⟨positive,by omega,even⟩
    have ht : 0 < 2*k+2 ∧ 2*k+2 ≤ 2*(k+1) ∧ (2*k+2) % 2 = 0 := by omega
    rw [branch_count,branch_count,ite_eq_right positive.ne',ite_eq_left he,
      ite_eq_right ht.1.ne',ite_eq_left ht]
  refine ⟨?_,?_,tree.nodup,tree.root,?_⟩
  · rw [← tree.heads] at h ⊢
    simpa [rename,Multiset.map_map,Function.comp_def] using h
  · rw [← tree.tails] at t ⊢
    simpa [rename,Multiset.map_map,Function.comp_def] using t
  intro x y e
  obtain ⟨⟨u,v⟩,uv,eq⟩ := Multiset.mem_map.mp e
  have hy : σ v = y := congrArg Prod.snd eq
  have r := relabel_path σ (tree.reach _ _ uv)
  rw [h₀,hy] at r
  exact r

end FixedTierMixing.Proof
