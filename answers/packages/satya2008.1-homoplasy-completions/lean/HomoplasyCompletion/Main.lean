module

public import HomoplasyCompletion.Defs

public section

namespace HomoplasyCompletion

open Finset
open scoped BigOperators

theorem reachable_append (family : Finset Mask) (rest : List (Finset Mask)) (target : Mask) :
    target ∈ reachable (family :: rest) ↔
      ∃ a ∈ family, ∃ b ∈ reachable rest, a ∪ b = target := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hab, heq⟩
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, heq⟩
  · rintro ⟨a, ha, b, hb, heq⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, heq⟩

theorem reachable_iff (families : List (Finset Mask)) (target : Mask) :
    target ∈ reachable families ↔
      ∃ picked : List Mask, List.Forall₂ (fun family mask => mask ∈ family) families picked ∧
        picked.foldr (· ∪ ·) ∅ = target := by
  induction families generalizing target with
  | nil =>
    constructor
    · intro h
      exact ⟨[], .nil, (Finset.mem_singleton.mp h).symm⟩
    · rintro ⟨picked, h, heq⟩
      cases h
      exact Finset.mem_singleton.mpr heq.symm
  | cons family families ih =>
    rw [reachable_append]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨picked, hp, heq⟩ := (ih b).mp hb
      exact ⟨a :: picked, .cons ha hp, by simp [heq]⟩
    · rintro ⟨picked, hp, heq⟩
      cases hp with
      | @cons _ b _ rest hb hrest =>
        exact ⟨b, hb, rest.foldr (· ∪ ·) ∅, (ih _).mpr ⟨rest, hrest, rfl⟩, heq⟩

theorem four_witness_rows {n m copies : ℕ} (h : Phase n m copies)
    (i j : Fin m) (hconflict : PairConflict h i j) :
    ∃ witness : Finset (Fin n), witness.card ≤ 4 ∧
      witness.biUnion (fun r => GametesInRow h r i j) = univ := by
  classical
  have allGametes (g : Gamete) : ∃ r, g ∈ GametesInRow h r i j := by
    have mem : g ∈ (univ : Finset (Fin n)).biUnion (fun r => GametesInRow h r i j) := by
      unfold PairConflict at hconflict
      simp [hconflict]
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp mem
    exact ⟨r, hr⟩
  choose row hrow using allGametes
  refine ⟨univ.image row, ?_, Finset.eq_univ_of_forall ?_⟩
  · exact Finset.card_image_le.trans (by decide)
  · intro g
    exact Finset.mem_biUnion.mpr ⟨row g, Finset.mem_image_of_mem row (mem_univ g), hrow g⟩

theorem actual_is_potential {n m copies : ℕ} (data : Data n m)
    (h : Phase n m copies) (i j : Fin m)
    (hfits : FitsOn data h univ) (hconflict : PairConflict h i j) :
    Potential (copies := copies) data i j := by
  exact ⟨h, hfits, hconflict⟩

theorem pair_assignment_iff {n m copies : ℕ} (data : Data n m) (i j : Fin m)
    (baseline : Phase n m copies) (hbase : FitsOn data baseline univ) :
    Potential (copies := copies) data i j ↔
      ∃ h : Phase n m copies, FitsOn data h {i, j} ∧ PairConflict h i j := by
  constructor
  · rintro ⟨h, hf, hc⟩
    exact ⟨h, fun r k d _ hd => hf r k d (mem_univ k) hd, hc⟩
  · rintro ⟨h, hf, hc⟩
    let combined : Phase n m copies := fun r c k =>
      if k ∈ ({i, j} : Finset (Fin m)) then h r c k else baseline r c k
    refine ⟨combined, ?_, ?_⟩
    · intro r k d _ hd
      by_cases hk : k ∈ ({i, j} : Finset (Fin m))
      · simpa only [Dose, combined, ite_eq_left hk] using hf r k d hk hd
      · simpa only [Dose, combined, ite_eq_right hk] using hbase r k d (mem_univ k) hd
    · simpa [PairConflict, GametesInRow, combined] using hc

theorem glue_phases {n m copies : ℕ} (data : Data n m)
    (groups : Finset (Sites m)) (hpartition : IsPartition groups)
    (localPhase : Sites m → Phase n m copies)
    (hlocal : ∀ block ∈ groups, FitsOn data (localPhase block) block) :
    ∃ h : Phase n m copies, FitsOn data h univ ∧
      ∀ block ∈ groups, EqualOn block h (localPhase block) := by
  classical
  have covered (i : Fin m) : ∃ block ∈ groups, i ∈ block := by
    have hi : i ∈ groups.biUnion id := by rw [hpartition.1]; exact mem_univ i
    exact Finset.mem_biUnion.mp hi
  choose block hblock hsite using covered
  have unique (i : Fin m) {B : Sites m} (hB : B ∈ groups) (hi : i ∈ B) : block i = B := by
    by_contra hne
    have hdis := hpartition.2 (block i) (hblock i) B hB hne
    exact (Finset.disjoint_left.mp hdis (hsite i)) hi
  let h : Phase n m copies := fun r c i => localPhase (block i) r c i
  refine ⟨h, ?_, ?_⟩
  · intro r i d _ hd
    exact hlocal (block i) (hblock i) r i d (hsite i) hd
  · intro B hB r c i hi
    change localPhase (block i) r c i = localPhase B r c i
    rw [unique i hB hi]

theorem hamming_additive {m : ℕ} (groups : Finset (Sites m))
    (hpartition : IsPartition groups) (a b : Word m) :
    HammingOn univ a b = ∑ block ∈ groups, HammingOn block a b := by
  classical
  let filt (block : Sites m) := block.filter (fun i => a i ≠ b i)
  have union : groups.biUnion filt = filt univ := by
    ext i
    simp only [filt, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨B, _, _, hi⟩
      exact ⟨mem_univ i, hi⟩
    · rintro ⟨_, hi⟩
      have inUnion : i ∈ groups.biUnion id := by
        rw [hpartition.1]
        exact mem_univ i
      obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp inUnion
      exact ⟨B, hB, hiB, hi⟩
  change (filt univ).card = ∑ block ∈ groups, (filt block).card
  rw [← union]
  apply Finset.card_biUnion
  intro B hB C hC hne
  exact (hpartition.2 B hB C hC hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Theorem 1 assumes the complete-data Buneman decomposition.
Both ordinary parsimony and the additive constant-site penalty fit this interface. -/
theorem optimal_completion_from_blocks {n m copies : ℕ} (data : Data n m)
    (groups : Finset (Sites m)) (hpartition : IsPartition groups)
    (globalCost : Phase n m copies → ℕ)
    (blockCost : Sites m → Phase n m copies → ℕ)
    (hdecompose : ∀ h : Phase n m copies, FitsOn data h univ →
      globalCost h = ∑ block ∈ groups, blockCost block h)
    (hlocality : ∀ block ∈ groups, ∀ h k, EqualOn block h k →
      blockCost block h = blockCost block k)
    (localPhase : Sites m → Phase n m copies)
    (hlocal : ∀ block ∈ groups, FitsOn data (localPhase block) block)
    (hoptimal : ∀ block ∈ groups, ∀ h, FitsOn data h block →
      blockCost block (localPhase block) ≤ blockCost block h) :
    ∃ h : Phase n m copies, FitsOn data h univ ∧
      globalCost h = (∑ block ∈ groups, blockCost block (localPhase block)) ∧
      ∀ k : Phase n m copies, FitsOn data k univ → globalCost h ≤ globalCost k := by
  obtain ⟨h, hfits, hglue⟩ := glue_phases data groups hpartition localPhase hlocal
  have optimalValue : globalCost h = ∑ block ∈ groups, blockCost block (localPhase block) := by
    rw [hdecompose h hfits]
    exact Finset.sum_congr rfl fun block hb => hlocality block hb h _ (hglue block hb)
  refine ⟨h, hfits, optimalValue, ?_⟩
  intro k hk
  rw [optimalValue, hdecompose k hk]
  apply Finset.sum_le_sum
  intro B hB
  exact hoptimal B hB k (fun r i d _ hd => hk r i d (mem_univ i) hd)

theorem projected_terminals {n m copies : ℕ} {data : Data n m}
    {vertices : Finset (Word m)} (hexplains : Explains (copies := copies) data vertices)
    (cols : Sites m) :
    ∃ h : Phase n m copies, FitsOn data h cols ∧
      ∀ r c, h r c ∈ vertices := by
  obtain ⟨h, hfits, hmem⟩ := hexplains
  exact ⟨h, fun r i d _ hd => hfits r i d (mem_univ i) hd, hmem⟩

end HomoplasyCompletion
