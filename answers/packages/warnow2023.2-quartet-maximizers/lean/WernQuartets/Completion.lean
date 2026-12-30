module
public import WernQuartets.Orders
public import WernQuartets.Local
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open LocalRanks

namespace Completion

private def early {n : ℕ} (hn : 6 ≤ n) : Placement n :=
  ⟨1,1,true,le_rfl,le_rfl,by omega,fun _ => rfl⟩

private def late {n : ℕ} (hn : 6 ≤ n) : Placement n :=
  ⟨n-3,n-3,true,by omega,le_rfl,by omega,fun _ => rfl⟩

private def middle : Placement 6 :=
  ⟨2,2,false,by decide,le_rfl,by decide,fun _ => rfl⟩

private lemma genetic_eq {n : ℕ} (hn : 6 ≤ n) :
    placementProfile (extreme hn) = edgeDeletedCycleProfile (⟨0,by omega⟩ : Fin n) := by
  rw [extreme_profile,edgeDeletedCycleProfile]
  apply congrArg caterpillar
  funext x
  have lt : geneticRank x < n := by unfold geneticRank; split_ifs <;> omega
  simp only [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt lt]

private lemma middle_eq : placementProfile middle = edgeDeletedCycleProfile (3 : Fin 6) := by
  let f (x : Fin 6) := (geneticRank x + 6 - 3) % 6
  have test : ∀ a b c d : Fin 6, Apart a b c d →
      (shape (rank middle) a b c d ↔
        max (f a) (f b) < min (f c) (f d) ∨ max (f c) (f d) < min (f a) (f b)) := by
    unfold Apart shape
    decide +kernel
  ext q
  rw [mem_shape]
  exact test _ _ _ _ (apart_quartet q)

private lemma early_cut {n : ℕ} (hn : 6 ≤ n) (x : Fin n) :
    (geneticRank x + n - (n-1)) % n = if x.val < 2 then 1 - x.val else x.val := by
  unfold geneticRank
  by_cases z : x.val = 0
  · rw [ite_eq_left z,ite_eq_left (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases o : x.val = 1
  · rw [ite_eq_right z,ite_eq_left o,ite_eq_left (by omega),
      show n-1+n-(n-1) = n by omega,Nat.mod_self]
    omega
  rw [ite_eq_right z,ite_eq_right o,ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

private lemma late_cut {n : ℕ} (hn : 6 ≤ n) (x : Fin n) :
    (geneticRank x + n - 1) % n = if x.val < 2 then n-1-x.val else x.val-2 := by
  unfold geneticRank
  by_cases z : x.val = 0
  · rw [ite_eq_left z,ite_eq_left (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases o : x.val = 1
  · rw [ite_eq_right z,ite_eq_left o,ite_eq_left (by omega),
      Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ite_eq_right z,ite_eq_right o,ite_eq_right (by omega),
    Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

private lemma early_eq {n : ℕ} (hn : 6 ≤ n) :
    placementProfile (early hn) = edgeDeletedCycleProfile (⟨n-1,by omega⟩ : Fin n) := by
  have low (x : Fin n) : rank (early hn) x = if x.val < 2 then 4 else 3*(x.val-1) := by
    simp only [rank,early,ite_true]
    split_ifs <;> omega
  ext q
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := apart_quartet q
  simp only [mem_shape,shape,low,edgeDeletedCycleProfile,caterpillar,Set.mem_ofPred_eq,
    early_cut hn,max_lt_iff,lt_min_iff]
  split_ifs <;> omega

private lemma late_eq {n : ℕ} (hn : 6 ≤ n) :
    placementProfile (late hn) = edgeDeletedCycleProfile (⟨1,by omega⟩ : Fin n) := by
  have high (x : Fin n) : rank (late hn) x =
      if x.val < 2 then 3*(n-3)+1 else 3*(x.val-1) := by
    simp only [rank,late,ite_true]
    split_ifs <;> omega
  ext q
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := apart_quartet q
  simp only [mem_shape,shape,high,edgeDeletedCycleProfile,caterpillar,Set.mem_ofPred_eq,
    late_cut hn,max_lt_iff,lt_min_iff]
  split_ifs <;> omega

private lemma description {n : ℕ} (hn : 6 ≤ n) (p : Placement n)
    (inj : Function.Injective (placementProfile (ell := n)))
    (good : placementProfile p ⊆ cycleSupport n) :
    (∃ cut : Fin n, placementProfile p = edgeDeletedCycleProfile cut) ↔
      p = extreme hn ∨ p = early hn ∨ p = late hn ∨
        (n = 6 ∧ ∃ cut : Fin n, cut.val = 3 ∧ placementProfile p = edgeDeletedCycleProfile cut) := by
  constructor
  · rintro ⟨cut,e⟩
    have cases : cut.val = 0 ∨ cut.val = n-1 ∨ cut.val = 1 ∨ n = 6 ∧ cut.val = 3 := by
      by_contra! no
      apply interior_cut_excluded hn cut (by omega) (by omega) (by omega)
      exact e ▸ good
    rcases cases with g|a|b|⟨six,k⟩
    · have eq : cut = ⟨0,by omega⟩ := Fin.ext g
      rw [eq] at e
      exact .inl (inj (e.trans (genetic_eq hn).symm))
    · have eq : cut = ⟨n-1,by omega⟩ := Fin.ext a
      rw [eq] at e
      exact .inr (.inl (inj (e.trans (early_eq hn).symm)))
    · have eq : cut = ⟨1,by omega⟩ := Fin.ext b
      rw [eq] at e
      exact .inr (.inr (.inl (inj (e.trans (late_eq hn).symm))))
    · exact .inr (.inr (.inr ⟨six,cut,k,e⟩))
  · rintro (rfl|rfl|rfl|⟨_,cut,_,e⟩)
    · exact ⟨_,genetic_eq hn⟩
    · exact ⟨_,early_eq hn⟩
    · exact ⟨_,late_eq hn⟩
    · exact ⟨cut,e⟩

private lemma count {n : ℕ} (hn : 6 ≤ n)
    (inj : Function.Injective (placementProfile (ell := n)))
    (good : ∀ p : Placement n, placementProfile p ⊆ cycleSupport n) :
    Set.ncard {p : Placement n | ∃ cut : Fin n, placementProfile p = edgeDeletedCycleProfile cut} =
      if n = 6 then 4 else 3 := by
  have ge : extreme hn ≠ early hn := fun e =>
    (show false ≠ true by decide) (congrArg Placement.cherry e)
  have gl : extreme hn ≠ late hn := fun e =>
    (show false ≠ true by decide) (congrArg Placement.cherry e)
  have el : early hn ≠ late hn := by
    intro e
    have ne : 1 = n-3 := congrArg Placement.leftGap e
    omega
  by_cases six : n = 6
  · subst n
    rw [ite_eq_left rfl,Set.ncard_eq_four]
    have gm : extreme hn ≠ middle := fun e =>
      (show (1 : ℕ) ≠ 2 by decide) (congrArg Placement.leftGap e)
    have em : early hn ≠ middle := fun e =>
      (show true ≠ false by decide) (congrArg Placement.cherry e)
    have lm : late hn ≠ middle := fun e =>
      (show true ≠ false by decide) (congrArg Placement.cherry e)
    refine ⟨extreme hn,early hn,late hn,middle,ge,gl,gm,el,em,lm,?_⟩
    ext p
    simp only [Set.mem_ofPred_eq,description hn p inj (good p),Set.mem_insert_iff,
      Set.mem_singleton_iff,true_and]
    refine or_congr_right (or_congr_right (or_congr_right ?_))
    constructor
    · rintro ⟨cut,k,e⟩
      have eq : cut = 3 := Fin.ext k
      rw [eq] at e
      exact inj (e.trans middle_eq.symm)
    · rintro rfl
      exact ⟨3,rfl,middle_eq⟩
  · rw [ite_eq_right six,Set.ncard_eq_three]
    refine ⟨extreme hn,early hn,late hn,ge,gl,el,?_⟩
    ext p
    simp only [Set.mem_ofPred_eq,description hn p inj (good p),Set.mem_insert_iff,
      Set.mem_singleton_iff,six,false_and,or_false]

end Completion

theorem completion_count {n : ℕ} (hn : 6 ≤ n) :
    Set.ncard {p : Placement n | ∃ cut : Fin n, placementProfile p = edgeDeletedCycleProfile cut} =
      if n = 6 then 4 else 3 := by
  exact Completion.count hn (placement_inj hn) (fun p => (placement_good hn p).2)

end WernQuartets
