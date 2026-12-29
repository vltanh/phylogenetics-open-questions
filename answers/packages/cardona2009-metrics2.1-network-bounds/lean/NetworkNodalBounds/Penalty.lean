module

public import NetworkNodalBounds.Ancestors

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

theorem injective_penalty (s : Finset (Fin n)) (f : Fin n → ℕ)
    (hf : Set.InjOn f ↑s) : (s.card - 1)^2 ≤ ∑ x ∈ s, (2*f x - 1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨x,hx,hm⟩ := exists_max_image s f hs
    have hb : s.card ≤ f x + 1 := by
      have h : s.image f ⊆ range (f x + 1) :=
        image_subset_iff.mpr fun y hy => mem_range.mpr (Nat.lt_succ_of_le (hm _ hy))
      simpa only [card_image_of_injOn hf,card_range] using card_le_card h
    have hi := ih (s.erase x) (erase_ssubset hx) (hf.mono (erase_subset _ _))
    rw [← add_sum_erase _ _ hx]
    have he := card_erase_add_one hx
    rcases Nat.eq_zero_or_pos (s.erase x).card with hh|hh
    · rw [hh] at he
      simp [← he]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [hk] at he hi
    rw [← he]
    simp only [Nat.succ_sub_one] at hi ⊢
    have hh : 2*k+1 ≤ 2*f x-1 := by omega
    apply le_trans _ (Nat.add_le_add hh hi)
    exact le_of_eq (by ring)

namespace Plan
variable (p : Plan n)

theorem penalty (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
    (s.card + p.extra i - (n-1))^2 ≤ ∑ j ∈ s, p.cost i j := by
  let t := s ∩ p.above i
  have hc : s.card + (p.above i).card ≤ n + t.card := by
    have hu := card_union_add_card_inter s (p.above i)
    have hb := card_le_univ (s ∪ p.above i)
    rw [Fintype.card_fin] at hb
    unfold t
    omega
  have he : s.card + p.extra i - (n-1) ≤ t.card - 1 := by
    have hh := p.rank_bounded (p.self i)
    unfold extra
    have ht : s.card < n := by
      have h := card_lt_card (show s ⊂ univ from ⟨subset_univ _,fun e => hi (e (mem_univ _))⟩)
      simpa using h
    omega
  unfold cost
  rw [← sum_filter,filter_mem_eq_inter]
  exact (Nat.pow_le_pow_left he 2).trans
    (injective_penalty t _ ((p.rank_inj _).mono (inter_subset_right)))

end Plan

theorem selected_penalty {n : ℕ} (hn : 2 ≤ n) (p : Plan n) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    (∑ j ∈ s, (p.net.split i j - 1)) + (s.card + p.extra i - (n-1))^2 ≤
      s.card * (n-2 + p.extra i) := by
  apply (Nat.add_le_add_left (p.penalty _ _ hi) _).trans
  rw [← sum_add_distrib]
  simpa using (Finset.sum_le_sum (s:=s) (f:=fun j => p.net.split i j - 1 + p.cost i j)
    (g:=fun _ => n-2+p.extra i) fun j hj => p.charge hn (fun e => hi (e ▸ hj)))

end NetworkNodalBoundsChallenge
