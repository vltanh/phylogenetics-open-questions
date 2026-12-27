module

public import CuttableEncoding.TransferDefs
public import CuttableEncoding.Certificates

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open Classical

variable {V W I : Type} {K : Kernel V I} {J : Kernel W I} {o : I → Prop}

lemma edge_count [Fintype V] (G : SimpleGraph V) :
    ∑ x, ∑ y, edge G x y = 2 * G.edgeSet.ncard := by
  have h (x : V) : ∑ y, edge G x y = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    simp only [edge,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp
  simp_rw [h]
  rw [G.sum_degrees_eq_twice_card_edges,edgeFinset_card,Nat.card_eq_fintype_card.symm,
    Nat.card_coe_set_eq]

variable [Fintype V] [Fintype W] [Fintype I]

omit [Fintype I] in
lemma sum_link (K : Kernel V I) (d : ∀ i, K.pin i false ≠ K.pin i true) (i : I) :
    ∑ x : V, edge K.whole (.inl x) (.inr i) = 2 := by
  have e (x : V) : edge K.whole (.inl x) (.inr i) =
      (if x = K.pin i false then 1 else 0) + (if x = K.pin i true then 1 else 0) := by
    by_cases h : x = K.pin i false
    · simp [edge,whole,link,h,d i]
    simp [edge,whole,link,h]
  simp [e,Finset.sum_add_distrib]

lemma weight (K : Kernel V I) (d : ∀ i, K.pin i false ≠ K.pin i true) :
    ∑ x, ∑ y, edge K.whole x y = 2 * K.rest.edgeSet.ncard + 4 * Fintype.card I := by
  have l (x y : V) : edge K.whole (.inl x) (.inl y) = edge K.rest x y := by
    by_cases h : K.rest.Adj x y <;> simp [edge,whole,link,h]
  have r (i j : I) : edge K.whole (.inr i) (.inr j) = 0 := by simp [edge,whole,link]
  have p (i : I) (x : V) : edge K.whole (.inr i) (.inl x) = edge K.whole (.inl x) (.inr i) := by
    simp [edge,adj_comm]
  simp only [Fintype.sum_sum_type,l,r,p,Finset.sum_add_distrib]
  have h : (∑ x : V, ∑ i : I, edge K.whole (.inl x) (.inr i)) = Fintype.card I * 2 := by
    rw [Finset.sum_comm]
    simp [sum_link K d]
  simp only [edge_count,h,sum_link K d,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

lemma same_size (d : K.Reads J o) (u : I)
    (p : ∀ i, K.pin i false ≠ K.pin i true) (q : ∀ i, J.pin i false ≠ J.pin i true) :
    K.rest.edgeSet.ncard = J.rest.edgeSet.ncard ∧ Nat.card V = Nat.card W := by
  obtain ⟨e,_,he,_⟩ := d u u u u
  have eq : (∑ x, ∑ y, edge K.whole x y) = ∑ x, ∑ y, edge J.whole x y := by
    refine Fintype.sum_equiv e _ _ (fun x => Fintype.sum_equiv e _ _ (fun y => ?_))
    simp [edge,he]
  rw [weight K p,weight J q] at eq
  have z := Nat.card_congr e
  rw [Nat.card_sum,Nat.card_sum] at z
  omega

lemma forest_of_size {G : SimpleGraph V}
    (h : G.edgeSet.ncard + Nat.card G.ConnectedComponent ≤ Nat.card V) : G.IsAcyclic := by
  obtain ⟨F,l,p,e⟩ := G.exists_isAcyclic_reachable_eq_le
  have eq := p.ncard_edgeSet_add_card_connectedComponent
  unfold ConnectedComponent at eq h
  rw [e] at eq
  have same : F = G := edgeSet_injective (Set.eq_of_subset_of_ncard_le (edgeSet_mono l) (by omega))
  exact same ▸ p

end Probe

end CuttableEncodingProof
