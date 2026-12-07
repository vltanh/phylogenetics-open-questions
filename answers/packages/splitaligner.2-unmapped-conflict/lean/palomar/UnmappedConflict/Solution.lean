module
public import UnmappedConflict.Model
import all UnmappedConflict.Model
public noncomputable section

namespace UnmappedConflict

open Finset
open scoped BigOperators

theorem unmapped_absent_balance {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) :
    ((gene \ projected).card : ℤ) - (projected \ gene).card =
      (gene.card : ℤ) - projected.card := by
  have hg := card_sdiff_add_card_inter gene projected
  have hp := card_sdiff_add_card_inter projected gene
  rw [inter_comm projected gene] at hp
  omega

theorem alternate_quartet_witness {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) (quartet : Pairing Taxon)
    (alt : ¬ Displays projected quartet) :
    Displays gene quartet ↔ Displays (gene \ projected) quartet := by
  constructor
  · rintro ⟨s, hs, hw⟩
    exact ⟨s, mem_sdiff.mpr ⟨hs, fun hp => alt ⟨s, hp, hw⟩⟩, hw⟩
  · rintro ⟨s, hs, hw⟩
    exact ⟨s, (mem_sdiff.mp hs).1, hw⟩

theorem alternate_profile_preserved {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) (quartets : List (Pairing Taxon))
    (alt : ∀ q ∈ quartets, ¬ Displays projected q) :
    supportCount quartets gene = supportCount quartets (gene \ projected) := by
  unfold supportCount
  apply congrArg List.length
  apply List.filter_congr
  intro q hq
  simp only [decide_eq_decide]
  exact alternate_quartet_witness gene projected q (alt q hq)

theorem split_recovered_from_ledger {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) :
    (projected \ (projected \ gene)) ∪ (gene \ projected) = gene := by
  ext s
  simp only [mem_union, mem_sdiff]
  by_cases h : s ∈ gene <;> by_cases hp : s ∈ projected <;> simp [h, hp]

theorem whole_split_witnesses_all_quartets {Taxon : Type*} [DecidableEq Taxon]
    (gene : Finset (Finset Taxon)) (side A B C D : Finset Taxon)
    (edge : side ∈ gene) (supports : side = A ∪ C)
    (separateB : Disjoint side B) (separateD : Disjoint side D) :
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, Displays gene ⟨a, c, b, d⟩ := by
  intro a ha b hb c hc d hd
  refine ⟨side, edge, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [supports]
    exact mem_union_left _ ha
  · rw [supports]
    exact mem_union_right _ hc
  · exact fun h => Finset.disjoint_left.mp separateB h hb
  · exact fun h => Finset.disjoint_left.mp separateD h hd

theorem path_unions_disjoint {Vertex : Type*} [DecidableEq Vertex]
    {m n : ℕ} (one : Fin m → Finset Vertex) (two : Fin n → Finset Vertex)
    (hLocal : ∀ i j, Disjoint (one i) (two j)) :
    Disjoint (univ.biUnion one) (univ.biUnion two) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hw
  exact Finset.disjoint_left.mp (hLocal i j) hi hj

theorem pooled_margins_match :
    (∀ side, splitFrequency ensembleI side = splitFrequency ensembleII side) ∧
      ensembleI.map (fun gene => gene ∩ reference) =
        ensembleII.map (fun gene => gene ∩ reference) := by
  decide +kernel

theorem pooled_quartet_profiles_differ :
    branchProfile ensembleI = (1, 2, 3) ∧
      branchProfile ensembleII = (1, 3, 2) := by
  decide +kernel

theorem two_locus_profiles_from_occurrence {Topology : Type*} [DecidableEq Topology]
    (first second : List Topology) (sameLength : first.length = second.length)
    (small : first.length ≤ 2)
    (sameSupport : ∀ topology, topology ∈ first ↔ topology ∈ second) :
    ∀ topology, first.count topology = second.count topology := by
  intro t
  rcases first with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · have he : second = [] := List.length_eq_zero_iff.mp sameLength.symm
    simp [he]
  · rcases second with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · simp at sameLength
    · have hx : a = x := by simpa using (sameSupport a).mp (by simp)
      subst x
      rfl
    · simp at sameLength
  · rcases second with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
    · simp at sameLength
    · simp at sameLength
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at sameSupport
      have hx := (sameSupport x).mpr (Or.inl rfl)
      have hy := (sameSupport y).mpr (Or.inr rfl)
      have ha := (sameSupport a).mp (Or.inl rfl)
      have hb := (sameSupport b).mp (Or.inr rfl)
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        simp_all [List.count_cons, add_comm]
    · simp at sameLength
  · simp at small

end UnmappedConflict
