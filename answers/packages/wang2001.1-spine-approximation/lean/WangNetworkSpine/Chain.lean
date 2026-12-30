module

public import WangNetworkSpine.Components

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}


variable {S T : Finset (Sites m)} {cs : List (Sites m)}

/-- `lem:zero` The zero label supplies the empty projection. -/
theorem Proof.zero_profile_member {n m : ℕ} (M : Matrix n m) (C : Sites m) :
    ∅ ∈ projections M C := by
  exact profile_iff.mpr ⟨M.zeroRow,by simp [M.atZero]⟩

lemma IsChain.sub (h : IsChain S cs) : cs.toFinset ⊆ S :=
  fun _ d => h.2 _ (List.mem_toFinset.mp d)

lemma IsChain.size (h : IsChain S cs) : cs.toFinset.card = cs.length :=
  List.toFinset_card_of_nodup h.1.nodup

lemma chain_bdd (S : Finset (Sites m)) :
    BddAbove {l : ℕ | ∃ cs, IsChain S cs ∧ cs.length = l} := by
  refine ⟨S.card,?_⟩
  rintro k ⟨cs,d,rfl⟩
  exact d.size ▸ card_le_card d.sub

lemma IsChain.le (h : IsChain S cs) : cs.length ≤ chainLength S :=
  le_csSup (chain_bdd S) ⟨cs,h,rfl⟩

/-- `lem:longest` A finite profile family attains its maximum chain length. -/
theorem Proof.longest_chain_attained {m : ℕ} (profiles : Finset (Sites m)) :
    ∃ p : List (Sites m),
      IsChain profiles p ∧ p.length = chainLength profiles := by
  exact Nat.sSup_mem (s := {l : ℕ | ∃ cs, IsChain profiles cs ∧ cs.length = l})
    ⟨0,[],by simp [IsChain]⟩ (chain_bdd profiles)

/-- `lem:single` Any chain cover pays at least the chain deficit in exceptions. -/
theorem Proof.single_path_lower {m : ℕ} (R : Finset (Sites m))
    (path : List (Sites m)) (hpath : IsChain R path)
    (exceptions : Finset (Sites m))
    (hcover : ∀ p ∈ R, p ∈ path ∨ p ∈ exceptions) :
    spineCost R ≤ exceptions.card := by
  have h : R ⊆ path.toFinset ∪ exceptions :=
    fun p t => mem_union.mpr ((hcover p t).imp List.mem_toFinset.mpr id)
  have e := (card_le_card h).trans (card_union_le _ _)
  unfold spineCost
  rw [hpath.size] at e
  have := hpath.le
  omega

lemma empty_start (h : IsChain S cs) (t : cs.length = chainLength S)
    (e : ∅ ∈ S) : ∃ ys, cs = ∅::ys := by
  have d : ∅ ∈ cs := by
    by_contra k
    have z : IsChain S (∅::cs) := by
      constructor
      · exact List.pairwise_cons.mpr ⟨fun p g =>
          ⟨empty_subset _, fun a => k ((Subset.antisymm a (empty_subset _)) ▸ g)⟩,h.1⟩
      · intro p u
        rcases List.mem_cons.mp u with rfl|u
        · exact e
        · exact h.2 _ u
    have := z.le
    simp only [List.length_cons] at this
    omega
  cases cs with
  | nil => simp at d
  | cons p ys =>
    rcases List.mem_cons.mp d with rfl|u
    · exact ⟨ys,rfl⟩
    exact False.elim (((List.pairwise_cons.mp h.1).1 _ u).2 (empty_subset _))

lemma profile_subset (h : R ∈ projections M C) : R ⊆ C := by
  obtain ⟨i,rfl⟩ := profile_iff.mp h
  exact inter_subset_right

lemma two_chain (e : ∅ ∈ S) (g : C ∈ S) (h : C ≠ ∅) : 2 ≤ chainLength S := by
  have k : IsChain S [∅,C] := by
    constructor
    · simp only [List.pairwise_cons,List.mem_singleton,forall_eq,List.not_mem_nil,
        false_implies,forall_const,List.Pairwise.nil,and_true]
      exact ⟨empty_subset _,fun t => h (Subset.antisymm t (empty_subset _))⟩
    · intro x u
      simp at u
      rcases u with rfl|rfl <;> assumption
  exact k.le

lemma chain_lb (h : (componentUnion M C).Nonempty) : 2 ≤ chainLength (projections M C) := by
  obtain ⟨i,t⟩ := h
  exact two_chain (Proof.zero_profile_member M C) (profile_mem M C i)
    (fun e => fibre_zero.mp (fibre_iff.mpr e) t)

lemma chain_full (h : (componentUnion M C).Nonempty) (e : C.card = 1) :
    spineCost (projections M C) = 0 := by
  have a : projections M C ⊆ C.powerset :=
    fun _ k => mem_powerset.mpr (profile_subset k)
  have b := card_le_card a
  simp [e] at b
  exact Nat.sub_eq_zero_of_le (b.trans (chain_lb h))

end
end WangNetworkSpineChallenge
