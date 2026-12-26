module
public import SparseSplits.Repair
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

variable {n m g b c : ℕ} {ι : Type} [Fintype ι]
  {N : Candidate n} {π : Groups n m ι} {X Z T : Alignment n m}

lemma Candidate.clean_admits (h : N.clean X) (good : N.valid g)
    (near : (changed π X Z).card ≤ b) : N ∈ feasible g π Z b :=
  mem_feasible.mpr ⟨good,budget h (by rwa [changed_comm])⟩

lemma enlarge (admit : N ∈ feasible g π Z b) (near : (changed π X Z).card ≤ c) :
    N ∈ feasible g π X (c+b) := by
  obtain ⟨valid,_,_,d,s⟩ := (repairSpec _ _ _).mp admit
  exact mem_feasible.mpr ⟨valid,budget s
    (le_trans (changed_triangle _ _ Z _) (Nat.add_le_add near d))⟩

lemma interpolate (near : (changed π X T).card ≤ c+b) (mask : sameMask X T) :
    ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ c ∧ (changed π Z T).card ≤ b := by
  let S := changed π X T
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (min_le_right c S.card)
  let Z : Alignment n m := fun j i => if π j i ∈ A then T j i else X j i
  refine ⟨Z,?_,?_,?_⟩
  · intro j i
    unfold Z
    split
    · exact mask j i
    · rfl
  · have small : A.card ≤ c := size.trans_le (min_le_left ..)
    refine le_trans (card_le_card ?_) small
    intro a ha
    obtain ⟨j,i,rfl,k⟩ := (mem_filter.mp ha).2
    by_contra e
    simp [Z,e] at k
  · have small : (S \ A).card ≤ b := by
      rw [card_sdiff_of_subset sub,size]
      change S.card ≤ c+b at near
      omega
    refine le_trans (card_le_card ?_) small
    intro a ha
    obtain ⟨j,i,rfl,k⟩ := (mem_filter.mp ha).2
    have off : π j i ∉ A := by intro e; simp [Z,e] at k
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,j,i,rfl,by simpa [Z,off] using k⟩,off⟩

theorem reachSpec {n m g : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (c b : ℕ) (N : Candidate n) :
    N ∈ feasible g π X (c+b) ↔
      ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ c ∧ N ∈ feasible g π Z b := by
  constructor
  · intro admit
    obtain ⟨valid,T,mask,d,s⟩ := (repairSpec _ _ _).mp admit
    obtain ⟨Z,fixMask,left,right⟩ := interpolate d mask
    exact ⟨Z,fixMask,left,mem_feasible.mpr ⟨valid,budget s right⟩⟩
  · rintro ⟨_,_,left,right⟩
    exact enlarge right left

theorem radiusSpec {n m g : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (c b : ℕ) (property : Candidate n → Prop) :
    forced g π X (c+b) property ↔
      ∀ Z, (changed π X Z).card ≤ c → forced g π Z b property := by
  constructor
  · exact fun keep _ d M h => keep M (enlarge h d)
  · intro keep M h
    obtain ⟨Z,_,d,k⟩ := (reachSpec _ _ _ _ _).mp h
    exact keep Z d M k

theorem ambiguity {n m g : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (b : ℕ) (property : Candidate n → Prop)
    (truth : Candidate n) (h : truth.valid g) (clean : truth.clean X) (holds : property truth)
    (fail : ¬forced g π X (2*b) property) :
    ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ b ∧ truth ∈ feasible g π Z b ∧
      ∃ rival ∈ feasible g π Z b, ¬property rival ∧
        ∀ decideFeature : Alignment n m → Prop,
          ¬((decideFeature Z ↔ property truth) ∧ (decideFeature Z ↔ property rival)) := by
  rw [two_mul,forced] at fail
  push Not at fail
  obtain ⟨N,near,wrong⟩ := fail
  obtain ⟨Z,mask,d,ok⟩ := (reachSpec π X b b N).mp near
  exact ⟨Z,mask,d,Candidate.clean_admits clean h d,N,ok,wrong,
    fun _ eq => wrong (eq.2.mp (eq.1.mpr holds))⟩

end SparseSplits
