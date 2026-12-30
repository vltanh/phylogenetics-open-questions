module

public import WangNetworkSpine.Assemble
public import WangNetworkSpine.Charge

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

variable {N : Network n m} {v w : Fin N.size}
  {J : Labels n} {T : Finset (Sites m)}

lemma inc_two (h : (componentUnion M C).Nonempty) : 2 ≤ (projections M C).card := by
  obtain ⟨i,j⟩ := h
  obtain ⟨x,p,q⟩ := union_iff.mp j
  have e : M.row i ∩ C ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨x,mem_inter.mpr ⟨q,p⟩⟩
  exact one_lt_card.mpr ⟨M.row i ∩ C, profile_mem _ _ _, ∅,Proof.zero_profile_member _ _,e⟩

lemma joint_profiles (hm : Nonredundant M) (hp : ConflictPartition M parts)
    (e : T ⊆ parts) (nt : T.Nonempty) :
    2 + ∑ C ∈ T, ((projections M C).card - 2) ≤ (projections M (sitesOf T)).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨C,c,q⟩ := T.exists_min_image (priority M) nt
    obtain ⟨t,j,B,b⟩ := split_min hm hp e c q
    have z := inc_two (part_active hm hp (e c))
    rw [t,← sum_erase_add _ _ c]
    rcases (T.erase C).eq_empty_or_nonempty with y|y
    · simp [y,sitesOf];omega
    have a := b.lower_add j
    have d := ih _ (erase_ssubset c) ((erase_subset _ _).trans e) y
    omega

lemma select_parts (M : Matrix n m) (parts : Finset (Sites m)) :
    ∃ T ⊆ parts, aggregate M parts + (sitesOf T).card ≤
      ∑ C ∈ T, ((projections M C).card - 2) := by
  let w := fun C => (projections M C).card - 2
  let T := (nontrivial parts).filter fun C => C.card < w C
  have a : aggregate M parts = ∑ C ∈ T, (w C - C.card) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro C g e
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun k => e (mem_filter.mpr ⟨g,k⟩))
  refine ⟨T,(filter_subset _ _).trans (filter_subset _ _),?_⟩
  have c : (sitesOf T).card ≤ ∑ C ∈ T, C.card := card_biUnion_le (t := id)
  rw [a]
  apply le_trans (Nat.add_le_add_left c _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun C t => (Nat.sub_add_cancel (mem_filter.mp t).2.le).le

/-- `thm:agg` Joint projection gives an aggregate excess bound with a unit bonus when positive. -/
theorem Proof.aggregate_lower {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    aggregate M parts ≤ cost N ∧ (0 < aggregate M parts → aggregate M parts < cost N) := by
  obtain ⟨T,e,t⟩ := select_parts M parts
  rcases T.eq_empty_or_nonempty with q|q
  · rw [q,sum_empty] at t
    omega
  have a := joint_profiles hnorm hp e q
  have d := Proof.projected_haplotype_lower M (sitesOf T) N h
  omega

end
end WangNetworkSpineChallenge
