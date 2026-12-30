module

public import TripletMax.CladeDefs
public import Mathlib.Algebra.Ring.Nat

@[expose] public section

namespace TripletMax

open Finset

theorem leaves_live (t : Tree) : (leaves t).Nonempty := by
  induction t with
  | leaf x => exact ⟨x, mem_singleton_self _⟩
  | fork l r il _ =>
    obtain ⟨x, hx⟩ := il
    exact ⟨_, mem_union_left _ hx⟩

theorem fork_sizes {l r : Tree} (h : Disjoint (leaves l) (leaves r)) :
    (leaves (.fork l r)).card = (leaves l).card + (leaves r).card := by
  exact card_union_of_disjoint h

theorem fresh_union {A B : Clade} (h : Disjoint A B) (hb : B.Nonempty) :
    A ⊂ A ∪ B := by
  obtain ⟨x, hx⟩ := hb
  exact (ssubset_iff_of_subset subset_union_left).mpr
    ⟨x, mem_union_right _ hx, fun a => disjoint_left.mp h a hx⟩

theorem cluster_facts {t : Tree} {A : Clade} (h : A ∈ clusters t) :
    A.Nonempty ∧ A ⊆ leaves t := by
  induction t with
  | leaf x =>
    rw [clusters, mem_singleton] at h
    subst A
    simp [leaves]
  | fork l r il ir =>
    rw [clusters, mem_insert, mem_union] at h
    rcases h with rfl|h|h
    · exact ⟨leaves_live (.fork l r), Subset.rfl⟩
    · exact ⟨(il h).1, (il h).2.trans subset_union_left⟩
    · exact ⟨(ir h).1, (ir h).2.trans subset_union_right⟩

theorem cluster_root (t : Tree) : leaves t ∈ clusters t := by
  cases t <;> simp [clusters, leaves]

theorem cluster_tip (t : Tree) (i : ℕ) (hi : i ∈ leaves t) : {i} ∈ clusters t := by
  induction t with
  | leaf x => simp [leaves] at hi; simp [clusters, hi]
  | fork l r il ir =>
    exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp hi).imp il ir))

theorem fork_clusters {l r : Tree} (hd : Disjoint (leaves l) (leaves r)) :
    leaves l ∪ leaves r ∉ clusters l ∪ clusters r ∧
    Disjoint (clusters l) (clusters r) := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact (fresh_union hd (leaves_live r)).2 (cluster_facts h).2
    · rw [union_comm] at h
      exact (fresh_union hd.symm (leaves_live l)).2 (cluster_facts h).2
  · apply disjoint_left.mpr
    intro A h k
    obtain ⟨⟨x,hx⟩,hl⟩ := cluster_facts h
    exact disjoint_left.mp hd (hl hx) ((cluster_facts k).2 hx)

theorem cluster_count (t : Tree) (h : WellFormed t) :
    (clusters t).card + 1 = 2 * (leaves t).card := by
  induction t with
  | leaf x => simp [clusters, leaves]
  | fork l r il ir =>
    obtain ⟨hl,hr,hd⟩ := h
    obtain ⟨hm,hn⟩ := fork_clusters hd
    rw [clusters, card_insert_of_notMem hm, card_union_of_disjoint hn, fork_sizes hd]
    have := il hl
    have := ir hr
    omega

theorem cluster_sum (w : Price) (t : Tree) (h : WellFormed t) :
    ∑ A ∈ clusters t, w A = price w t + ∑ x ∈ leaves t, w {x} := by
  induction t with
  | leaf x => simp [clusters, leaves, price]
  | fork l r il ir =>
    obtain ⟨hl,hr,hd⟩ := h
    obtain ⟨hm,hn⟩ := fork_clusters hd
    rw [clusters, sum_insert hm, sum_union hn, il hl, ir hr, leaves, sum_union hd, price]
    omega

theorem singleton_on (x : ℕ) : On {x} (.leaf x) := by exact ⟨trivial, rfl⟩

theorem fork_on {l r : Tree} {A B : Clade}
    (hl : On A l) (hr : On B r) (d : Disjoint A B) : On (A ∪ B) (.fork l r) := by
  rw [← hl.2, ← hr.2] at d ⊢
  exact ⟨⟨hl.1, hr.1, d⟩, rfl⟩

theorem species_exists (A : Clade) (h : A.Nonempty) : ∃ t, On A t := by
  induction A using Finset.induction_on with
  | empty => simp at h
  | @insert a A ha ih =>
    rcases eq_empty_or_nonempty A with rfl|ne
    · exact ⟨_, singleton_on a⟩
    obtain ⟨t, ht⟩ := ih ne
    exact ⟨_, by simpa using fork_on (singleton_on a) ht (by simpa using ha)⟩

theorem support_iff (P : Family) (A : Clade) : A ∈ support P ↔ freq P A ≠ 0 := by
  induction P with
  | nil => simp [support, freq]
  | cons g P ih =>
    change A ∈ clusters g ∪ support P ↔
      (if A ∈ clusters g then 1 else 0) + freq P A ≠ 0
    by_cases h : A ∈ clusters g <;> simp [ih, h]

theorem rf_identity (s t : Tree) :
    fullRF s t + 2 * shared (clusters s) (clusters t) =
      (clusters s).card + (clusters t).card := by
  have d : Disjoint (clusters s \ clusters t) (clusters t \ clusters s) := by
    apply disjoint_left.mpr
    intro x hx kx
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp kx).1
  rw [fullRF, card_union_of_disjoint d, shared]
  have := card_sdiff_add_card_inter (clusters s) (clusters t)
  have rev := card_sdiff_add_card_inter (clusters t) (clusters s)
  rw [inter_comm] at rev
  omega

theorem match_count (t g : Tree) :
    (∑ A ∈ clusters t, if A ∈ clusters g then 1 else 0) =
      shared (clusters t) (clusters g) := by
  rw [← sum_filter]
  have hs : (clusters t).filter (· ∈ clusters g) = clusters t ∩ clusters g := by
    ext A
    simp
  simp [hs, shared]
  rfl

theorem support_sum (t : Tree) (P : Family) :
    (∑ A ∈ clusters t, freq P A) =
      (P.map (fun g => shared (clusters t) (clusters g))).sum := by
  induction P with
  | nil => simp [freq]
  | cons g P ih =>
    have eq : freq (g :: P) =
        fun A => (if A ∈ clusters g then 1 else 0) + freq P A := rfl
    rw [eq, sum_add_distrib, ih, match_count]
    rfl

theorem total_identity (t : Tree) (P : Family) (h : ∀ g ∈ P, On (leaves t) g)
    (ht : WellFormed t) :
    sumRF t P + 2 * ∑ A ∈ clusters t, freq P A = 2 * P.length * (clusters t).card := by
  rw [support_sum]
  induction P with
  | nil => simp [sumRF]
  | cons g P ih =>
    have hg := h g (by simp)
    have eq : (clusters g).card = (clusters t).card := by
      have c := cluster_count g hg.1
      rw [hg.2] at c
      have := cluster_count t ht
      omega
    have a := rf_identity t g
    have b := ih (fun x hx => h x (by simp [hx]))
    change fullRF t g + sumRF t P + 2 * (shared (clusters t) (clusters g) +
      (P.map (fun g => shared (clusters t) (clusters g))).sum) =
      2 * (P.length + 1) * (clusters t).card
    rw [Nat.mul_add 2 P.length 1, Nat.add_mul, Nat.mul_one]
    omega

/-- `lem:price` RF maximization is internal cluster price minimization. -/
theorem full_rf_price (X : Clade) (P : Family) (t : Tree)
    (ht : On X t) (h : ∀ g ∈ P, On X g) :
    sumRF t P + 2 * price (freq P) t = 2 * P.length * (X.card - 1) := by
  have one (x : ℕ) (hx : x ∈ leaves t) : freq P {x} = P.length := by
    induction P with
    | nil => rfl
    | cons g P ih =>
      have hg := h g (by simp)
      have hc := cluster_tip g x (by rw [hg.2, ← ht.2]; exact hx)
      change (if {x} ∈ clusters g then 1 else 0) + freq P {x} = P.length + 1
      rw [ih (fun y hy => h y (by simp [hy])), ite_eq_left hc, Nat.add_comm]
  have total := total_identity t P (ht.2.symm ▸ h) ht.1
  rw [cluster_sum _ _ ht.1, sum_congr rfl one, sum_const, nsmul_eq_mul, ht.2] at total
  change sumRF t P + 2 * (price (freq P) t + X.card * P.length) = _ at total
  have hc := cluster_count t ht.1
  rw [ht.2] at hc
  have hs : (clusters t).card = X.card - 1 + X.card := by omega
  rw [hs, Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 P.length X.card,
    Nat.mul_comm P.length X.card] at total
  omega

end TripletMax
