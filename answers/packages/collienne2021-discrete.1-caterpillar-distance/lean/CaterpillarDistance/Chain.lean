import CaterpillarDistance.Subdivision
import TimeTreeLimit.Walks

/-! Nested prefix clades encode ranked caterpillars without orienting their
bottom cherry.  Attachment profiles and equal-time facets are concrete. -/

noncomputable section
open scoped BigOperators

namespace CaterpillarDistance

def prefixClade {n : ℕ} (o : FineOrder n) (j : Fin (n + 1)) :
    Finset (Fin (n + 2)) :=
  Finset.univ.filter (fun a => (o.symm a).val ≤ j.val + 1)

structure CatChamber (n : ℕ) where
  clades : Fin (n + 1) → Finset (Fin (n + 2))
  realizes : ∃ o : FineOrder n, ∀ j, clades j = prefixClade o j

def catOfOrder {n : ℕ} (o : FineOrder n) : CatChamber n :=
  ⟨prefixClade o, o, fun _ => rfl⟩

theorem cat_ext {n : ℕ} {c d : CatChamber n} (h : c.clades = d.clades) : c = d := by
  cases c
  cases d
  cases h
  rfl

def chosenOrder {n : ℕ} (c : CatChamber n) : FineOrder n :=
  Classical.choose c.realizes

theorem chosenOrder_realizes {n : ℕ} (c : CatChamber n) (j : Fin (n + 1)) :
    c.clades j = prefixClade (chosenOrder c) j :=
  Classical.choose_spec c.realizes j

def parentSlot {n : ℕ} (p : Fin (n + 2)) : Fin (n + 1) :=
  ⟨p.val - 1, by have := p.isLt; omega⟩

theorem parentSlot_zero {n : ℕ} : parentSlot (0 : Fin (n + 2)) = 0 := by
  apply Fin.ext
  rfl

theorem parentSlot_succ {n : ℕ} (i : Fin (n + 1)) : parentSlot i.succ = i := by
  apply Fin.ext
  simp [parentSlot]

theorem parentSlot_monotone {n : ℕ} : Monotone (parentSlot (n := n)) := by
  intro i j hij
  change i.val - 1 ≤ j.val - 1
  exact Nat.sub_le_sub_right hij 1

def catParent {n : ℕ} (c : CatChamber n) (a : Fin (n + 2)) : Fin (n + 1) :=
  parentSlot ((chosenOrder c).symm a)

theorem mem_prefix_iff {n : ℕ} (o : FineOrder n)
    (a : Fin (n + 2)) (j : Fin (n + 1)) :
    a ∈ prefixClade o j ↔ parentSlot (o.symm a) ≤ j := by
  simp only [prefixClade, Finset.mem_filter, Finset.mem_univ, true_and]
  change (o.symm a).val ≤ j.val + 1 ↔ (o.symm a).val - 1 ≤ j.val
  omega

theorem mem_clade_iff {n : ℕ} (c : CatChamber n)
    (a : Fin (n + 2)) (j : Fin (n + 1)) :
    a ∈ c.clades j ↔ catParent c a ≤ j := by
  rw [chosenOrder_realizes, mem_prefix_iff]
  rfl

/-- The attachment slot is independent of the chosen ordering of the bottom cherry. -/
theorem catParent_realizer {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j) (a : Fin (n + 2)) :
    catParent c a = parentSlot (o.symm a) := by
  have hiff : ∀ j, catParent c a ≤ j ↔ parentSlot (o.symm a) ≤ j := by
    intro j
    rw [← mem_clade_iff, ho, mem_prefix_iff]
  apply le_antisymm
  · exact (hiff _).mpr le_rfl
  · exact (hiff _).mp le_rfl

theorem catParent_of_order {n : ℕ} (o : FineOrder n) (a : Fin (n + 2)) :
    catParent (catOfOrder o) a = parentSlot (o.symm a) :=
  catParent_realizer _ o (fun _ => rfl) a

def catProfile {n : ℕ} (c : CatChamber n) (u : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) : Profile (Fin (n + 2)) where
  height a := u (catParent c a)
  base := u 0
  nonnegative := hu.1 0
  lower a := hu.2 (Fin.zero_le _)
  cherry := by
    refine ⟨chosenOrder c 0, chosenOrder c (0 : Fin (n + 1)).succ,
      fine_order_cherry_distinct _, ?_, ?_⟩
    · simp [catParent, parentSlot]
    · simp [catParent, parentSlot]

theorem catProfile_inFine {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j)
    (u : TimeTreeLimit.Clock (n + 1)) (hu : TimeTreeLimit.Cone u) :
    InFine o (catProfile c u hu) := by
  intro i j hij
  change u (catParent c (o i)) ≤ u (catParent c (o j))
  rw [catParent_realizer c o ho, catParent_realizer c o ho,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hu.2 (parentSlot_monotone hij)

theorem catProfile_clocks {n : ℕ} (c : CatChamber n) (o : FineOrder n)
    (ho : ∀ j, c.clades j = prefixClade o j)
    (u : TimeTreeLimit.Clock (n + 1)) (hu : TimeTreeLimit.Cone u) :
    fineClocks o (catProfile c u hu) = u := by
  funext i
  change u (catParent c (o i.succ)) = u i
  rw [catParent_realizer c o ho, Equiv.symm_apply_apply, parentSlot_succ]

theorem fineClocks_cone {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (ho : InFine o h) :
    TimeTreeLimit.Cone (fineClocks o h) := by
  constructor
  · intro i
    exact h.nonnegative.trans (h.lower _)
  · intro i j hij
    apply ho
    change i.val + 1 ≤ j.val + 1
    exact Nat.add_le_add_right hij 1

theorem profile_from_fine {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (ho : InFine o h) :
    catProfile (catOfOrder o) (fineClocks o h) (fineClocks_cone o h ho) = h := by
  apply profile_ext
  funext a
  change fineClocks o h (catParent (catOfOrder o) a) = h.height a
  rw [catParent_of_order]
  let p := o.symm a
  have ha : o p = a := o.apply_symm_apply a
  by_cases hp : p = 0
  · have ha0 : a = o 0 := by simpa [hp] using ha.symm
    rw [ha0]
    simp only [Equiv.symm_apply_apply, parentSlot_zero, fineClocks]
    rw [fine_second_minimum ho, fine_first_minimum ho]
  · have hps : (parentSlot p).succ = p := by
      apply Fin.ext
      have hpv : p.val ≠ 0 := fun h => hp (Fin.ext h)
      change (p.val - 1) + 1 = p.val
      omega
    change h.height (o (parentSlot p).succ) = h.height a
    rw [hps, ha]

def CatAdj {n : ℕ} (i : TimeTreeLimit.Slot (n + 1)) (c d : CatChamber n) : Prop :=
  c.clades ≠ d.clades ∧ ∀ j : Fin (n + 1), j ≠ i.lo → c.clades j = d.clades j

theorem equal_clock_of_cut_membership {n : ℕ}
    (i : TimeTreeLimit.Slot (n + 1)) (u : TimeTreeLimit.Clock (n + 1))
    (htie : u i.lo = u i.hi) (r s : Fin (n + 1))
    (hcuts : ∀ j, j ≠ i.lo → (r ≤ j ↔ s ≤ j)) : u r = u s := by
  have hilo : i.hi ≠ i.lo := by
    intro h
    have hv := congrArg Fin.val h
    simp only [TimeTreeLimit.Slot.hi, TimeTreeLimit.Slot.lo] at hv
    omega
  have lohi : i.lo ≤ i.hi := by
    change i.val ≤ i.val + 1
    omega
  have forward : ∀ r s : Fin (n + 1), r < s →
      (∀ j, j ≠ i.lo → (r ≤ j ↔ s ≤ j)) → u r = u s := by
    intro r s hrs hrel
    have hr : r = i.lo := by
      by_contra hne
      exact (not_le_of_gt hrs) ((hrel r hne).mp le_rfl)
    have hsle : s ≤ i.hi := (hrel i.hi hilo).mp (by simpa [hr] using lohi)
    have hs : s = i.hi := by
      apply Fin.ext
      rw [hr] at hrs
      have h1 : i.val < s.val := hrs
      have h2 : s.val ≤ i.val + 1 := hsle
      change s.val = i.val + 1
      omega
    rw [hr, hs, htie]
  rcases lt_trichotomy r s with hrs | hrs | hsr
  · exact forward r s hrs hcuts
  · rw [hrs]
  · exact (forward s r hsr (fun j hj => (hcuts j hj).symm)).symm

/-- A genuine consecutive-prefix change at a tied pair changes no leaf attachment. -/
theorem cat_facet_profile {n : ℕ} (i : TimeTreeLimit.Slot (n + 1))
    (c d : CatChamber n) (u : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) (htie : u i.lo = u i.hi) (hadj : CatAdj i c d) :
    catProfile c u hu = catProfile d u hu := by
  apply profile_ext
  funext a
  apply equal_clock_of_cut_membership i u htie
  intro j hj
  rw [← mem_clade_iff, ← mem_clade_iff, hadj.2 j hj]

theorem cat_segment_cost {n : ℕ} (c : CatChamber n)
    (u v : TimeTreeLimit.Clock (n + 1))
    (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v) :
    fineCost (chosenOrder c) (catProfile c u hu) (catProfile c v hv) =
      TimeTreeLimit.l1 u v := by
  unfold fineCost
  rw [catProfile_clocks c (chosenOrder c) (chosenOrder_realizes c),
    catProfile_clocks c (chosenOrder c) (chosenOrder_realizes c)]
  rfl

/-- All weakly ordered representatives of one profile have the same clocks. -/
theorem equal_profile_sorted_clocks {n : ℕ} (h : Profile (Fin (n + 2)))
    (o p : FineOrder n) (ho : InFine o h) (hp : InFine p h) :
    fineClocks o h = fineClocks p h := by
  have heq := Tuple.unique_monotone ho hp
  funext i
  exact congrFun heq i.succ

/-- An adjacent leaf transposition changes only its intervening prefix. -/
theorem adjacent_prefix_unchanged {n : ℕ} (o : FineOrder n)
    (r : Fin (n + 1)) (j : Fin (n + 1)) (hne : r.val ≠ j.val + 1) :
    prefixClade (swapFineOrder o r.castSucc r.succ) j = prefixClade o j := by
  apply Finset.ext
  intro a
  simp only [prefixClade, Finset.mem_filter, Finset.mem_univ, true_and]
  change (Equiv.swap r.castSucc r.succ (o.symm a)).val ≤ j.val + 1 ↔
    (o.symm a).val ≤ j.val + 1
  by_cases hl : o.symm a = r.castSucc
  · rw [hl, Equiv.swap_apply_left]
    change r.val + 1 ≤ j.val + 1 ↔ r.val ≤ j.val + 1
    omega
  · by_cases hr : o.symm a = r.succ
    · rw [hr, Equiv.swap_apply_right]
      change r.val ≤ j.val + 1 ↔ r.val + 1 ≤ j.val + 1
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hl hr]

/-- Swapping the first two leaves is the same ranked tree, not a metric edge. -/
theorem cat_bottom_swap {n : ℕ} (o : FineOrder n) :
    catOfOrder (swapFineOrder o 0 (0 : Fin (n + 1)).succ) = catOfOrder o := by
  apply cat_ext
  funext j
  exact adjacent_prefix_unchanged o (0 : Fin (n + 1)) j (by simp)

def rankSwapSlot {n : ℕ} (r : Fin (n + 1)) (hr : 0 < r.val) :
    TimeTreeLimit.Slot (n + 1) :=
  ⟨r.val - 1, by have := r.isLt; omega⟩

/-- Every remaining adjacent leaf swap is exactly one ranked-caterpillar NNI. -/
theorem cat_adjacent_swap {n : ℕ} (o : FineOrder n)
    (r : Fin (n + 1)) (hr : 0 < r.val) :
    CatAdj (rankSwapSlot r hr) (catOfOrder o)
      (catOfOrder (swapFineOrder o r.castSucc r.succ)) := by
  constructor
  · intro heq
    let j := (rankSwapSlot r hr).lo
    have hm : o r.castSucc ∈ prefixClade o j := by
      rw [mem_prefix_iff, Equiv.symm_apply_apply]
      change r.val - 1 ≤ r.val - 1
      exact le_rfl
    have hn : o r.castSucc ∉ prefixClade (swapFineOrder o r.castSucc r.succ) j := by
      simp only [prefixClade, Finset.mem_filter, Finset.mem_univ, true_and]
      change ¬ (Equiv.swap r.castSucc r.succ (o.symm (o r.castSucc))).val ≤
        (r.val - 1) + 1
      rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]
      change ¬ r.val + 1 ≤ (r.val - 1) + 1
      omega
    have hj := congrFun heq j
    change prefixClade o j = prefixClade (swapFineOrder o r.castSucc r.succ) j at hj
    rw [hj] at hm
    exact hn hm
  · intro j hj
    have hne : r.val ≠ j.val + 1 := by
      intro heq
      apply hj
      apply Fin.ext
      change j.val = r.val - 1
      omega
    exact (adjacent_prefix_unchanged o r j hne).symm

theorem adjacent_tie_clock {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (r : Fin (n + 1)) (hr : 0 < r.val)
    (htie : h.height (o r.castSucc) = h.height (o r.succ)) :
    fineClocks o h (rankSwapSlot r hr).lo =
      fineClocks o h (rankSwapSlot r hr).hi := by
  have hlo : ((rankSwapSlot r hr).lo).succ = r.castSucc := by
    apply Fin.ext
    change (r.val - 1) + 1 = r.val
    omega
  have hhi : ((rankSwapSlot r hr).hi).succ = r.succ := by
    apply Fin.ext
    change ((r.val - 1) + 1) + 1 = r.val + 1
    omega
  simpa only [fineClocks, hlo, hhi] using htie

end CaterpillarDistance

end
