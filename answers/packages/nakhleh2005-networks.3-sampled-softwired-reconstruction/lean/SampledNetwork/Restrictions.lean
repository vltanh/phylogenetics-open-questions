module

public import SampledNetwork.Surplus

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}


namespace Network

variable [DecidableEq V]

def locals (N : Network V X) (B : Finset V) (s : V → V) : V → V :=
  fun v => if v ∈ B ∧ N.retic v then s v else v

lemma encode_bound {α : Type} [DecidableEq α] (F : (V → V) → α) (R : Finset V)
    (retics : ∀ x ∈ R, N.retic x)
    (determines : ∀ u v, N.legalSwitch u → N.legalSwitch v →
      (∀ x ∈ R, u x = v x) → F u = F v) :
    ((univ.filter N.legalSwitch).image F).card ≤ 2 ^ R.card := by
  obtain ⟨d, hd⟩ := N.choose_switch
  let results := (univ.filter N.legalSwitch).image F
  have pre (a : ↥results) : ∃ u, N.legalSwitch u ∧ F u = a.val := by
    obtain ⟨u, h, e⟩ := mem_image.mp a.property
    exact ⟨u,(mem_filter.mp h).2,e⟩
  choose p hp ep using pre
  let code (a : ↥results) := R.filter fun x => p a x = d x
  rw [← card_powerset, ← card_attach (s := results)]
  refine card_le_card_of_injOn code (fun a _ => mem_powerset.mpr (filter_subset _ _)) ?_
  intro a _ b _ eq
  apply Subtype.ext
  rw [← ep, ← ep b]
  apply determines _ _ (hp a) (hp b)
  intro x hx
  have mem (c : ↥results) : x ∈ code c ↔ p c x = d x := by simp [code, hx]
  have iff : p a x = d x ↔ p b x = d x := by rw [← mem, ← mem, eq]
  have r := retics x hx
  obtain ⟨u,v,_,pa⟩ := parents r
  have aa := (pa _).mp (hp a _ r)
  have ab := (pa _).mp (hp b _ r)
  have ad := (pa _).mp (hd _ r)
  grind

lemma state_count (N : Network V X) (B : Finset V) :
    (N.localStates B).card ≤ 2 ^ (B.filter N.retic).card := by
  apply encode_bound (locals N B) _ (fun _ hx => (mem_filter.mp hx).2)
  intro s t _ _ agree
  funext x
  unfold locals
  split
  · next h => exact agree _ (mem_filter.mpr h)
  rfl

lemma active_bound [Fintype X] (h : N.binaryTreeChild) {k : ℕ} (hk : N.levelAtMost k) :
    N.activeStates.card ≤ (Fintype.card X - 1) / 2 * 2 ^ k := by
  obtain ⟨i,_⟩ := h.witness N.root
  have count := h.core.active_count univ ⟨i,mem_univ _⟩
  rw [card_univ] at count
  unfold activeStates
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _ ∈ N.activeBlocks univ, 2 ^ k := by
      refine sum_le_sum fun B hb => le_trans card_image_le ?_
      exact le_trans (N.state_count B)
        (Nat.pow_le_pow_right (by decide) (hk B (mem_filter.mp hb).1))
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ count

omit [DecidableEq V] in
lemma projection [DecidableEq X] {T : Finset X} (st : S ⊆ T) {C : Finset X} :
    C ∈ N.projectedClusters s S ↔ C.Nonempty ∧ C ≠ S ∧
      ∃ D ∈ N.projectedClusters s T, D ∩ S = C := by
  have eq (x : V) : N.desc s T x ∩ S = N.desc s S x := by
    ext i
    simp only [mem_inter, mem_desc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨st h.1,h.2⟩,h.1⟩⟩
  constructor
  · intro hc
    obtain ⟨ne,pr,x,rfl⟩ := project_iff.mp hc
    refine ⟨ne,pr,N.desc s T x,project_iff.mpr ⟨?_,?_,x,rfl⟩,eq _⟩
    · obtain ⟨i,hi⟩ := ne
      rw [← eq] at hi
      exact ⟨i,(mem_inter.mp hi).1⟩
    intro same
    apply pr
    rw [← eq,same,inter_eq_right.mpr st]
  rintro ⟨ne,pr,D,hd,rfl⟩
  obtain ⟨_,_,x,rfl⟩ := project_iff.mp hd
  exact project_iff.mpr ⟨ne,pr,x,(eq _).symm⟩

end Network

namespace Proof

open Network

/-- Lemma `lem:count`. A bound by the number of active switch bits. -/
theorem count_local_restrictions {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (k : ℕ) (hk : N.levelAtMost k) :
    (N.activeBlocks S).card ≤ (S.card - 1) / 2 ∧
    (N.restrictions S).card ≤ 2 ^ (k * ((S.card - 1) / 2)) := by
  let R := (N.activeBlocks S).biUnion fun B => B.filter N.retic
  have n := hN.core.active_count S hS
  refine ⟨n,le_trans (encode_bound (fun s => N.projectedClusters s S) R ?_ ?_)
    (Nat.pow_le_pow_right (by decide) ?_)⟩
  · intro x hx
    obtain ⟨_,_,y⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp y).2
  · intro s t hs ht same
    apply local_switching N hN S hS s t hs ht
    exact fun B hb x hx hh => same x (mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨hx,hh⟩⟩)
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _ ∈ N.activeBlocks S, k := sum_le_sum fun B hb => hk B (mem_filter.mp hb).1
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ n

/-- Lemma `lem:triple`. Projecting a proper cluster detects a rooted triple. -/
theorem triple_projection {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ s, N.legalSwitch s ∧ ({a,b} : Finset X) ∈ N.projectedClusters s {a,b,c}) ↔
      ∃ C ∈ N.softwired, C ∩ ({a,b,c} : Finset X) = {a,b} := by
  have non : ({a,b} : Finset X).Nonempty := by
    apply card_pos.mp
    simp [hab]
  obtain ⟨_, _⟩ := hN.witness (N.leaf a)
  have proper : ({a,b} : Finset X) ≠ {a,b,c} := by
    intro eq
    have mem : c ∈ ({a,b} : Finset X) := by rw [eq]; simp
    simp [hac.symm,hbc.symm] at mem
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨_,_,D,hD,eq⟩ := (projection (subset_univ _) (N := N)).mp h
    exact ⟨D,mem_filter.mpr ⟨mem_univ _,s,hs,hD⟩,eq⟩
  rintro ⟨D,hD,eq⟩
  obtain ⟨s,hs,hc⟩ := (mem_filter.mp hD).2
  exact ⟨s,hs,(projection (subset_univ _)).mpr ⟨non,proper,D,hc,eq⟩⟩

end Proof

end

end SampledNetwork
