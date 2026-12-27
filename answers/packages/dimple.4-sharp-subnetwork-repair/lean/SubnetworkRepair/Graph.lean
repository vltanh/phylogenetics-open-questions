module

public import SubnetworkRepair.Merger

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

lemma count_members {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (k : ℕ) :
    (∑ v : V, if v ∈ S then k else 0) = S.card * k := by
  rw [← sum_filter,filter_univ_mem,sum_const]
  rfl

lemma count_incoming {V : Type*} [Fintype V] [DecidableEq V] (children : V → Finset V) :
    (∑ v : V, (univ.filter (fun u => v ∈ children u)).card) =
      ∑ u : V, (children u).card := by
  calc
    _ = ∑ v : V, ∑ u : V, if v ∈ children u then 1 else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter,sum_const]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [count_members,mul_one]

theorem binary_bound {V R : Type*} [Fintype V] [DecidableEq V]
    (children : V → Finset V) (root : V) (fork retic : Finset V)
    (disjoint : Disjoint fork retic)
    (outgoing : ∀ v, (children v).card =
      (if v ∈ fork then 2 else 0) + (if v ∈ retic then 1 else 0))
    (incoming : ∀ v, (Finset.univ.filter (fun u => v ∈ children u)).card +
      (if v ∈ ({root} : Finset V) then 1 else 0) = 1 + (if v ∈ retic then 1 else 0))
    (pool : Finset R) (event : (↥retic) ↪ (↥pool)) :
    Fintype.card V + 1 = 2 * ((Finset.univ \ (fork ∪ retic)).card + retic.card) ∧
      Fintype.card V + 1 ≤ 2 * ((Finset.univ \ (fork ∪ retic)).card + pool.card) := by
  have hsum := card_inter_add_card_sdiff (univ : Finset V) (fork ∪ retic)
  rw [univ_inter, card_union_of_disjoint disjoint,card_univ] at hsum
  have out : (∑ u : V, (children u).card) = 2 * fork.card + retic.card := by
    simp only [outgoing,sum_add_distrib,count_members,mul_one,mul_comm _ 2]
  have inc := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => incoming v)
  rw [sum_add_distrib,sum_add_distrib,count_incoming,count_members,count_members,sum_const,
    card_singleton,card_univ] at inc
  simp only [smul_eq_mul,mul_one] at inc
  have size := binary_size ((univ \ (fork ∪ retic)).card) _ _ _ out (by omega)
  have rep := Fintype.card_le_of_embedding event
  rw [Fintype.card_coe,Fintype.card_coe] at rep
  omega

end SubnetworkRepairProof
