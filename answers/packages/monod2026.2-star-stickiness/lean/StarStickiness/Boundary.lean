module

public import StarStickiness.Population

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {X : Type*} [Fintype X] [DecidableEq X]

def boundary (w : Finset (LeafPair X)) : Finset (LeafPair X) :=
  univ.filter fun f => f ∉ w ∧ ∃ a b c, ∃ hab : a ≠ b, ∃ hac : a ≠ c,
    pairOf a b hab ∈ w ∧ f = pairOf a c hac

theorem boundary_size (w : Finset (LeafPair X)) (hp : PartitionSet w)
    (he : w.Nonempty) (hf : w ≠ univ) : Fintype.card X - 1 ≤ (boundary w).card := by
  obtain ⟨e,-,he'⟩ := not_subset.mp fun h => hf (Subset.antisymm (subset_univ _) h)
  obtain ⟨a,b,c,hab,hac,_,hin,hout⟩ := mixed_incident w he ⟨e,he'⟩
  have hex : ∀ x, ∃ f : LeafPair X, x ≠ a → f ∈ boundary w ∧ x ∈ f.val ∧
      ∀ y ∈ f.val, y = x ∨ y = a ∨ y = c := by
    intro x
    by_cases hax : a = x
    · exact ⟨e,fun h => (h hax.symm).elim⟩
    by_cases hx : pairOf a x hax ∈ w
    · have hxc : x ≠ c := by rintro rfl; exact hout hx
      have hh : pairOf x c hxc ∉ w :=
        fun h => hout (partition_iff.mp hp a x c hax hac hxc hx h)
      rw [pair_flip hax] at hx
      refine ⟨pairOf x c hxc,fun _ => ⟨mem_filter.mpr ⟨mem_univ _,hh,
        x,a,c,Ne.symm hax,hxc,hx,rfl⟩,by simp [pairOf],?_⟩⟩
      intro y hy
      simp [pairOf] at hy
      exact hy.imp_right Or.inr
    refine ⟨pairOf a x hax,fun _ => ⟨mem_filter.mpr ⟨mem_univ _,hx,
      a,b,x,hab,hax,hin,rfl⟩,by simp [pairOf],?_⟩⟩
    intro y hy
    simp [pairOf] at hy
    exact hy.elim (fun h => Or.inr (Or.inl h)) Or.inl
  choose edge h using hex
  rw [← card_univ,← card_erase_of_mem (mem_univ a)]
  apply card_le_card_of_injOn edge (fun x hx => (h x (mem_erase.mp hx).1).1)
  intro x hx y hy hxy
  have hx' := (mem_erase.mp hx).1
  have hy' := (mem_erase.mp hy).1
  have h1 := (h y hy').2.2 x (hxy ▸ (h x hx').2.1)
  have h2 := (h x hx').2.2 y (hxy.symm ▸ (h y hy').2.1)
  exact h1.elim id fun h1' => h2.elim Eq.symm fun h2' =>
    (h1'.resolve_left hx').trans (h2'.resolve_left hy').symm

def gain (w : Finset (LeafPair X)) (f : LeafPair X) (y : LeafPair X → ℝ) : ℝ :=
  bit (f ∈ MaximumSet y ∧ (MaximumSet y ∩ w).Nonempty)

theorem incident_swap [Nonempty (LeafPair X)] (w : Finset (LeafPair X))
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hin : pairOf a b hab ∈ w) {y : LeafPair X → ℝ} (hy : Ultra y) :
    bit (pairOf a b hab ∈ MaximumSet y) ≤ gain w (pairOf a c hac) y +
      gain w (pairOf a c hac) (relabel (Equiv.swap a b) y) := by
  have h1 : relabelPair (Equiv.swap a b) (pairOf a b hab) = pairOf a b hab := by
    rw [relabel_pair]
    apply Subtype.ext
    simp [pairOf,pair_comm]
  have h2 : relabelPair (Equiv.swap a b) (pairOf a c hac) = pairOf b c hbc := by
    rw [relabel_pair]
    apply Subtype.ext
    simp [pairOf,Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  unfold gain
  simp only [bit_eq]
  by_cases h : pairOf a b hab ∈ MaximumSet y
  · have hm : pairOf a b hab ∈ MaximumSet (relabel (Equiv.swap a b) y) := by
      rwa [max_relabel,h1]
    have he : (MaximumSet y ∩ w).Nonempty := ⟨_,mem_inter.mpr ⟨h,hin⟩⟩
    have he' : (MaximumSet (relabel (Equiv.swap a b) y) ∩ w).Nonempty :=
      ⟨_,mem_inter.mpr ⟨hm,hin⟩⟩
    have hor := other_max hy a c b hac hab hbc.symm h
    rw [pair_flip hbc.symm] at hor
    rcases hor with h'|h'
    · rw [ite_eq_left (And.intro h' he)]
      split_ifs <;> norm_num
    have hx : pairOf a c hac ∈ MaximumSet (relabel (Equiv.swap a b) y) := by
      rwa [max_relabel,h2]
    rw [ite_eq_left (And.intro hx he')]
    split_ifs <;> norm_num
  rw [ite_eq_right h]
  split_ifs <;> norm_num

theorem orbit_gain [Nonempty (LeafPair X)] (w : Finset (LeafPair X))
    {f : LeafPair X} (hf : f ∈ boundary w) {y : LeafPair X → ℝ} (hy : Ultra y) :
    (Fintype.card (Equiv.Perm X) : ℝ) * (MaximumSet y).card ≤
      2 * (Fintype.card (LeafPair X) : ℝ) * ∑ p : Equiv.Perm X, gain w f (relabel p y) := by
  obtain ⟨hout,a,b,c,hab,hac,hin,rfl⟩ := (mem_filter.mp hf).2
  have hbc : b ≠ c := by rintro rfl; exact hout hin
  have h := sum_le_sum (fun p (_ : p ∈ univ) =>
    incident_swap w hab hac hbc hin (ultra_relabel hy p))
  have he : (∑ p : Equiv.Perm X, gain w (pairOf a c hac)
      (relabel (Equiv.swap a b) (relabel p y))) =
      ∑ p : Equiv.Perm X, gain w (pairOf a c hac) (relabel p y) := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b))
    intro p
    have eq : relabel (Equiv.swap a b) (relabel p y) = relabel (p * Equiv.swap a b) y := by
      funext e
      simp only [relabel,relabel_mul]
    rw [eq]
    rfl
  rw [sum_add_distrib,he] at h
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card (LeafPair X)))
  rw [(orbit_counts _ _ (max_relabel y)).2.1] at hh
  linarith


theorem count_boundary (w : Finset (LeafPair X)) (y : LeafPair X → ℝ) :
    ((MaximumSet y ∩ w).card : ℝ) + (∑ f ∈ boundary w, gain w f y) ≤
      (MaximumSet y).card * bit (MaximumSet y ∩ w).Nonempty := by
  by_cases he : (MaximumSet y ∩ w).Nonempty
  · have hd : Disjoint (MaximumSet y ∩ w) (MaximumSet y ∩ boundary w) := by
      apply disjoint_left.mpr
      intro f h h'
      exact (mem_filter.mp (mem_inter.mp h').2).2.1 (mem_inter.mp h).2
    have h := card_le_card (show (MaximumSet y ∩ w) ∪ (MaximumSet y ∩ boundary w) ⊆
      MaximumSet y from union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint hd] at h
    simp only [gain,he,and_true,count_inter]
    simp only [bit_eq,ite_true,mul_one]
    exact_mod_cast h
  simp [gain,bit_eq,not_nonempty_iff_eq_empty.mp he]

theorem boundary_orbit [Nonempty (LeafPair X)] (w : Finset (LeafPair X))
    {y : LeafPair X → ℝ} (hy : Ultra y) :
    ((boundary w).card : ℝ) * Fintype.card (Equiv.Perm X) ≤
      2 * (Fintype.card (LeafPair X) : ℝ) * ∑ p : Equiv.Perm X, RayDifference (relabel p y) w := by
  obtain ⟨hcard,-,hinter⟩ := orbit_counts _ _ (max_relabel y)
  have h := sum_le_sum (fun p (_ : p ∈ univ) => count_boundary w (relabel p y))
  simp_rw [hcard,sum_add_distrib,← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card (LeafPair X)))
  rw [mul_add,hinter w] at hh
  have hg := sum_le_sum (fun f (hf : f ∈ boundary w) => orbit_gain w hf hy)
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at hg
  have hp : 0 < ((MaximumSet y).card : ℝ) := by exact_mod_cast card_pos.mpr (max_ne y)
  have hm := mul_le_mul_of_nonneg_left (minimum_average w y) hp.le
  apply (mul_le_mul_iff_right₀ hp).mp
  simp only [bit_eq] at hh hm
  unfold RayDifference
  rw [sum_sub_distrib]
  linarith

theorem partition_orbit [Nonempty (LeafPair X)]
    (w : Finset (LeafPair X)) (hp : PartitionSet w) (he : w.Nonempty) (hf : w ≠ univ)
    {y : LeafPair X → ℝ} (hy : Ultra y) :
    (Fintype.card (Equiv.Perm X) : ℝ) ≤ Fintype.card X *
      ∑ p : Equiv.Perm X, RayDifference (relabel p y) w := by
  have hs : 2 * Fintype.card (LeafPair X) ≤ Fintype.card X * (boundary w).card := by
    rw [pair_count,Nat.choose_two_right,Nat.mul_comm 2]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (boundary_size w hp he hf))
  have hs' : 2 * (Fintype.card (LeafPair X) : ℝ) ≤ (Fintype.card X : ℝ) * (boundary w).card :=
    by exact_mod_cast hs
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (Fintype.card (LeafPair X) : ℝ))).mp
  have h := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) (Fintype.card (Equiv.Perm X)))
  have h' := mul_le_mul_of_nonneg_left (boundary_orbit w hy)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  linarith

end StarStickinessDraft
