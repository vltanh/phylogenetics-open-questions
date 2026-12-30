module

public import TripartitionFibres.Insertion
public import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G : Network n}
open Network

theorem Schedule.count (s : Schedule G) :
    (∏ x ∈ G.senders, (s.eligible x).card) ≤ ∏ i ∈ range (n - 1), (2 * i + 1) := by
  let j := fun x => n - 1 - G.senders.card + s.rank x - 1
  have hi : Set.InjOn j ↑G.senders := by
    intro x hx y hy eq
    have := s.rank_positive hx
    have := s.rank_positive hy
    unfold j at eq
    exact s.injective hx hy (by omega)
  have hs : G.senders.image j ⊆ range (n - 1) := by
    intro i hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    rw [mem_range]
    have := retic_bound s.valid
    have := sender_bound s.valid
    have := s.rank_positive hx
    have := s.bounded x
    unfold j
    omega
  calc
    _ ≤ ∏ i ∈ G.senders.image j, (2 * i + 1) := by
      rw [prod_image hi]
      apply prod_le_prod
      intro x hx
      have := s.eligible_card hx
      have := s.rank_positive hx
      unfold j
      omega
    _ ≤ _ := prod_le_prod_of_subset_of_one_le hs (fun _ _ _ => by omega)

theorem common_support_odd_bound {n m : ℕ} (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ ∏ i ∈ range (n - 1), (2 * i + 1) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  let a : Fin m := ⟨0,hm⟩
  obtain ⟨s⟩ := schedule_exists (hG a)
  choose f hf using fun i => make_skeleton (hG a) (hG i) (common a i)
  choose q hq using fun i => s.code_exists (hf i)
  have hi : Function.Injective q := by
    intro i j eq
    by_contra hn
    exact distinct i j hn (Schedule.records_iso (hf i) (hf j) (hq i)
      (by rw [eq]; exact hq j))
  have hc : Fintype.card (Fin m) ≤
      Fintype.card ((x : ↥(G a).senders) → ↥(s.eligible x.val)) :=
    Fintype.card_le_of_injective q hi
  simp only [Fintype.card_pi,Fintype.card_coe,Fintype.card_fin] at hc
  rw [prod_coe_sort (G a).senders (fun y => (s.eligible y).card)] at hc
  exact hc.trans s.count

theorem common_support_upper_bound {n m : ℕ} (hn : 3 ≤ n)
    (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ 2 ^ (8 * n) * (4 * n) ^ (n - 1) := by
  apply (common_support_odd_bound G hG common distinct).trans
  have h : ∀ i ∈ range (n - 1), 2 * i + 1 ≤ 4 * n := by
    intro i hi
    have := mem_range.mp hi
    omega
  have hp := prod_le_pow_card (range (n-1)) _ _ h
  rw [card_range] at hp
  exact hp.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

end TripartitionFibresChallenge
