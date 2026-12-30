module

public import LocusQuartets.RootTriples

@[expose] public section

namespace LocusQuartets.Root

/-- Each entering lineage carries at most two of the focal species.
Consequently no triple can have coalesced inside that lineage. -/
def SmallCarriers (p : Pattern) : Prop := ∀ i : ℕ, colors p (2^i) ≤ 2

private theorem single_present (i m : ℕ) :
    present (2^i) m = if i ∈ lineages m then 1 else 0 := by
  rw [← present_single]
  simp only [present, Nat.and_comm (2^i)]

theorem doubles_small : SmallCarriers doubles := by
  intro i
  have hx : lineages 3 = {1,0} := by decide +kernel
  have hy : lineages 12 = {3,2} := by decide +kernel
  have hz : lineages 16 = {4} := by decide +kernel
  have hw : lineages 32 = {5} := by decide +kernel
  simp only [colors, doubles, single_present, hx, hy, hz, hw, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega

theorem central_small : SmallCarriers central := by
  intro i
  have hx : lineages 3 = {1,0} := by decide +kernel
  have hy : lineages 5 = {2,0} := by decide +kernel
  have hz : lineages 8 = {3} := by decide +kernel
  have hw : lineages 16 = {4} := by decide +kernel
  simp only [colors, central, single_present, hx, hy, hz, hw, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs <;> omega

variable {p : Pattern} {u : Pick} {m k : ℕ} {t : Tree}

theorem hits_le (hu : u ∈ copies p m) (k : ℕ) : hits u k ≤ colors p k := by
  have one (i c : ℕ) (hc : i ∈ lineages c) : present k (2^i) ≤ present k c := by
    rw [present_single]
    by_cases hi : i ∈ lineages k
    · have h : k &&& c ≠ 0 := fun h' => Finset.disjoint_left.mp
        ((bit_disjoint _ _).mpr h') hi hc
      rw [ite_eq_left hi]
      simp [present,h]
    · rw [ite_eq_right hi]
      exact Nat.zero_le _
  obtain ⟨hx,hy,hz,hw⟩ := (mem_copies _ _ _).mp hu
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one _ _ hx.2)
    (one _ _ hy.2)) (one _ _ hz.2)) (one _ _ hw.2)

theorem hits_full (hu : u ∈ copies p m) : hits u m = 4 := by
  have h : Separate p m 0 := by simp [Separate,colors,present]
  rw [(h.selected (u := u) (by rwa [Nat.or_zero])).1, copies_full hu]

theorem SmallCarriers.leaf (hp : SmallCarriers p) (hu : u ∈ copies p m)
    (hk : (lineages k).card = 1) : hits u k ≤ 2 := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hk
  have he : k = 2^i := lineages.injective (by rw [hi]; simp [lineages])
  exact (hits_le hu k).trans (he.symm ▸ hp i)

private theorem triple_exists_aux (hp : SmallCarriers p) (hu : u ∈ copies p m)
    (ht : t.On k) {q : Finset (Fin 4)} (hq : q.card = 3) (hq' : q ⊆ below u t.mask) :
    ∃ l r, Tree.join l r ∈ t.nodes ∧ AtFork u q l.mask r.mask := by
  classical
  induction ht with
  | leaf k hk =>
    have hle := Finset.card_le_card hq'
    rw [hq, below_card, Tree.mask] at hle
    have := hp.leaf hu hk
    omega
  | @join k i j l r _ _ _ _ _ ihl ihr =>
    by_cases hl : q ⊆ below u l.mask
    · obtain ⟨a,b,h,h'⟩ := ihl hl
      exact ⟨a,b,Tree.node_trans (by
        rw [Tree.nodes, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inl l.root_mem)) h,h'⟩
    by_cases hr : q ⊆ below u r.mask
    · obtain ⟨a,b,h,h'⟩ := ihr hr
      exact ⟨a,b,Tree.node_trans (by
        rw [Tree.nodes, Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr r.root_mem)) h,h'⟩
    exact ⟨l,r,Tree.root_mem _,hq',hl,hr⟩

/-- Every chosen triple has its most recent common ancestor at a root
merger, independently of the within-lineage topologies. -/
theorem triple_exists (hp : SmallCarriers p) (ht : t.On m) (hu : u ∈ copies p m)
    {q : Finset (Fin 4)} (hq : q.card = 3) :
    ∃ l r, Tree.join l r ∈ t.nodes ∧ AtFork u q l.mask r.mask := by
  apply triple_exists_aux hp hu ht hq
  have hfull : below u m = Finset.univ := Finset.eq_univ_of_card _
    (by rw [below_card, hits_full hu, Fintype.card_fin])
  rw [ht.mask_eq, hfull]
  exact Finset.subset_univ _

end LocusQuartets.Root
