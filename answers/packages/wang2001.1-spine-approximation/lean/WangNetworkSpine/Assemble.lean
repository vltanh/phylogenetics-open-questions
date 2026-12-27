module

public import WangNetworkSpine.Attach

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h : ℕ} {M : Matrix n m} {P Q R : Sites m}
  {F S U : Finset (Sites m)} {A : Sites m}

variable {B C J x y : Sites m} {cs : List (Sites m)}
  {T Y : Finset (Sites m)}


variable {parts : Finset (Sites m)}


/-- `thm:path` A single longest chain pays once for each remaining profile. -/
theorem Proof.one_spine_realizes {n m : ℕ} (M : Matrix n m) :
    Achievable M (spineCost (projections M Finset.univ)) := by
  by_cases h : (componentUnion M univ).Nonempty
  · have a : Base M ∅ univ ∅ := ⟨Proof.zero_profile_member _ _,by simp⟩
    have y := (start_ready M).extend (disjoint_empty_left _) h a
    simp only [empty_union,zero_add] at y
    exact y.complete
  have e : ∀ i, M.row i = ∅ := by
    intro i
    refine eq_empty_of_forall_notMem fun x u =>
      h ⟨i,union_iff.mpr ⟨x,mem_univ _,u⟩⟩
  have r : projections M univ = {∅} := by
    ext p
    rw [profile_iff,mem_singleton]
    exact ⟨by rintro ⟨i,rfl⟩;simp [e],fun d => ⟨M.zeroRow,by simp [e,d]⟩⟩
  have t : IsChain ({∅} : Finset (Sites m)) [∅] := by simp [IsChain]
  have a : spineCost (projections M univ) = 0 := by
    rw [r,spineCost,card_singleton]
    exact Nat.sub_eq_zero_of_le t.le
  rw [a]
  exact (Can.start m).finish (fun i => by simp [e]) (fun p j => ⟨M.zeroRow,
    (e _).trans (mem_singleton.mp j).symm⟩)

def sitesOf (T : Finset (Sites m)) := T.biUnion id

lemma sites_iff {i : Fin m} : i ∈ sitesOf T ↔ ∃ D ∈ T, i ∈ D := by simp [sitesOf]

lemma part_active (hm : Nonredundant M) (hp : ConflictPartition M parts)
    (hc : C ∈ parts) : (componentUnion M C).Nonempty := by
  obtain ⟨x,h⟩ := (hp.2.1 _ hc).1
  exact (hm.1 x).mono (sup_union h M)

lemma partition_union (hp : ConflictPartition M parts) : sitesOf parts = univ :=
  eq_univ_of_forall fun _ => sites_iff.mpr (hp.1 _)

lemma split_min (hm : Nonredundant M) (hp : ConflictPartition M parts)
    (e : T ⊆ parts) (hc : C ∈ T) (h : ∀ D ∈ T, priority M C ≤ priority M D) :
    let A := sitesOf (T.erase C)
    sitesOf T = A ∪ C ∧ Disjoint A C ∧ ∃ B, Base M A C B := by
  refine ⟨?_,?_,?_⟩
  · calc
      sitesOf T = sitesOf (insert C (T.erase C)) := by rw [insert_erase hc]
      _ = _ := by rw [sitesOf,biUnion_insert,union_comm];rfl
  · refine disjoint_left.mpr ?_
    intro x d u
    obtain ⟨D,v,y⟩ := sites_iff.mp d
    obtain ⟨n,t⟩ := mem_erase.mp v
    exact disjoint_left.mp (hp.2.2 _ (e t) _ (e hc) n) y u
  · obtain ⟨i,r⟩ := part_active hm hp (e hc)
    refine ⟨_,profile_mem _ _ i,?_⟩
    intro j w
    ext x
    by_cases g : x ∈ sitesOf (T.erase C)
    · obtain ⟨D,v,y⟩ := sites_iff.mp g
      obtain ⟨n,t⟩ := mem_erase.mp v
      obtain ⟨p,s⟩ := below_union hp (e hc) (e t) n.symm (h D t)
      have a := (fibre_iff.mp (s w)).trans (fibre_iff.mp (s r)).symm
      have b := Finset.ext_iff.mp a x
      simpa only [mem_inter,g,y,and_true] using b
    · simp [g]

lemma assemble (hm : Nonredundant M) (hp : ConflictPartition M parts)
    (e : T ⊆ parts) :
    Prepared M (sitesOf T) (∑ C ∈ T, spineCost (projections M C)) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|v
    · simpa [sitesOf] using start_ready M
    obtain ⟨C,c,q⟩ := T.exists_min_image (priority M) v
    obtain ⟨t,j,B,b⟩ := split_min hm hp e c q
    rw [t,← sum_erase_add _ _ c]
    exact (ih _ (erase_ssubset c) ((erase_subset _ _).trans e)).extend j
      (part_active hm hp (e c)) b

/-- `thm:decompose` Attach local mutation paths in decreasing order of component priority. -/
theorem Proof.decomposed_spines_realize {n m : ℕ} (M : Matrix n m)
    (hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts) :
    Achievable M (decomposedCost M parts) := by
  have t := assemble hnorm hp (Subset.rfl : parts ⊆ parts)
  rw [partition_union hp] at t
  have e : decomposedCost M parts = ∑ C ∈ parts, spineCost (projections M C) := by
    apply sum_subset (filter_subset _ _)
    intro C h d
    have l := card_pos.mpr (hp.2.1 _ h).1
    exact chain_full (part_active hnorm hp h)
      (by have : ¬ 2 ≤ C.card := fun k => d (mem_filter.mpr ⟨h,k⟩);omega)
  rw [e]
  exact t.complete

end
end WangNetworkSpineChallenge
