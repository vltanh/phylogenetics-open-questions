module

public import OrdinalLCA.Base

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

variable {n : ℕ} {E : Edges n} {s : Finset (Fin n)} {z v : Fin n}

lemma mem_interior : v ∈ interior E s z ↔
    v ∉ s ∧ Below E z v ∧ ∃ u ∈ s, Below E v u := by
  simp [interior]

lemma erase_bound (t : Finset (Fin n)) (a : Fin n) : t.card ≤ (t.erase a).card + 1 := by
  by_cases h : a ∈ t
  · exact (card_erase_add_one h).symm.le
  · simp [erase_eq_of_notMem h]

lemma interior_mass (top : Topological E) (anti : separate E s)
    (common : ∀ u ∈ s, Below E z u) :
    s.card - 1 ≤ ∑ v ∈ interior E s z, (indegree E v - 1) := by
  let t := interior E s z
  let d := (s ∪ t).erase z
  have ex (u : Fin n) (hu : u ∈ d) : ∃ v ∈ t, E u v = true := by
    obtain ⟨hne, hu'⟩ := mem_erase.mp hu
    have hh : Below E z u ∧ ∃ a ∈ s, Below E u a := by
      rcases mem_union.mp hu' with hs | ht
      · exact ⟨common u hs, u, hs, Below.refl _⟩
      · exact (mem_interior.mp ht).2
    obtain ⟨v, ev, hv⟩ := hh.1.first hne
    obtain ⟨a, ha, h⟩ := hh.2
    have hva := (Below.edge ev).trans h
    have hn : v ∉ s := by
      intro hs
      exact (top u v ev).not_ge ((anti _ hs _ ha hva).symm ▸ h.le top)
    exact ⟨v, mem_interior.mpr ⟨hn, hv, a, ha, hva⟩, ev⟩
  have hc : d.card ≤ ∑ v ∈ t, indegree E v := by
    calc
      _ = ∑ u ∈ d, (1 : ℕ) := by simp
      _ ≤ ∑ u ∈ d, ∑ v ∈ t, if E u v = true then 1 else 0 := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨v, hv, he⟩ := ex u hu
        rw [← card_filter]
        exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, he⟩⟩
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun v _ => ?_
        rw [← card_filter]
        exact card_le_card (filter_subset_filter _ (subset_univ d))
  have hs : ∑ v ∈ t, indegree E v ≤ (∑ v ∈ t, (indegree E v - 1)) + t.card := by
    simpa [sum_add_distrib] using
      sum_le_sum (s := t) (fun v _ => show indegree E v ≤ indegree E v - 1 + 1 by omega)
  have hd : Disjoint s t := disjoint_left.mpr fun _ hu hv => (mem_interior.mp hv).1 hu
  have hcard := card_union_of_disjoint hd
  have herase := erase_bound (s ∪ t) z
  change s.card - 1 ≤ ∑ v ∈ t, (indegree E v - 1)
  unfold d at hc
  omega

lemma local_bound (cap : ℕ) (degree : ∀ v, indegree E v ≤ cap)
    (t : Finset (Fin n)) :
    ∑ v ∈ t, (indegree E v - 1) ≤ (t ∩ hybrids E).card * (cap - 1) := by
  calc
    _ = ∑ v ∈ t ∩ hybrids E, (indegree E v - 1) := by
      symm
      apply sum_subset inter_subset_left
      intro v hv hn
      have hne : ¬ 2 ≤ indegree E v := fun h =>
        hn (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      omega
    _ ≤ ∑ _v ∈ t ∩ hybrids E, (cap - 1) :=
      sum_le_sum fun v _ => Nat.sub_le_sub_right (degree v) _
    _ = _ := by simp

lemma disjoint_regions {s' : Finset (Fin n)} {z' : Fin n}
    (top : Topological E) (apart : ∀ b ∈ s', Below E z b → z = b) :
    Disjoint (interior E s z) (interior E s' z') := by
  rw [disjoint_left]
  intro m hm hm'
  obtain ⟨hne, _, a, ha, hma⟩ := mem_interior.mp hm'
  have hzm := (mem_interior.mp hm).2.1
  have he := apart a ha (hzm.trans hma)
  subst a
  exact hne ((hma.eq hzm top).symm ▸ ha)

theorem packing_costs {n h : ℕ} (E : Edges n) (top : Topological E)
    (s : Fin h → Finset (Fin n)) (z : Fin h → Fin n)
    (anti : ∀ i, separate E (s i)) (common : ∀ i, ∀ a ∈ s i, Below E (z i) a)
    (apart : ∀ i j, i < j → ∀ a ∈ s j, Below E (z i) a → z i = a) :
    (∑ i, ((s i).card - 1)) ≤ branchMass E ∧
    ∀ cap : ℕ, 2 ≤ cap → (∀ v, indegree E v ≤ cap) →
      (∑ i, mergerQuota cap (s i).card) ≤ (hybrids E).card := by
  let r := fun i => interior E (s i) (z i)
  have hd : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint r := by
    intro i _ j _ hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact disjoint_regions top (apart i j hlt)
    · exact (disjoint_regions top (apart j i hgt)).symm
  have hl (i) := interior_mass top (anti i) (common i)
  constructor
  · calc
      _ ≤ ∑ i, ∑ v ∈ r i, (indegree E v - 1) := sum_le_sum fun i _ => hl i
      _ = ∑ v ∈ univ.biUnion r, (indegree E v - 1) := (sum_biUnion hd).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  · intro cap hc he
    have hd' : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
        (fun i => r i ∩ hybrids E) :=
      fun _ hi _ hj hn => (hd hi hj hn).mono inter_subset_left inter_subset_left
    calc
      _ ≤ ∑ i, (r i ∩ hybrids E).card := sum_le_sum fun i _ =>
        quota_le hc ((hl i).trans (local_bound cap he (r i)))
      _ = _ := (card_biUnion hd').symm
      _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

end OrdinalLCA
