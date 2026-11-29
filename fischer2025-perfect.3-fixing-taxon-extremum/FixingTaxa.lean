import FixingClosure
import FixingPartition

/-! From a collection of taxon subsets to covered quadruples and the
    Steel--Sanderson four-way criterion. Completion is sufficient because
    any missed cut is itself a nonempty stable family. -/
namespace FixingExtremum

open Finset
variable {α : Type*} [DecidableEq α]

/-- A four-set counts once if at least one observed locus contains it. -/
def coveredQuartets (U : Finset α) (loci : Finset (Finset α)) :=
  (U.powersetCard 4).filter (fun F => ∃ L ∈ loci, F ⊆ L)

/-- Every partition into four nonempty taxon classes has a transversal
    completely observed at one locus. -/
def DecisiveCoverage (U : Finset α) (loci : Finset (Finset α)) : Prop :=
  ∀ P, IsPartition 4 U P → ∃ F, Transversal P F ∧ ∃ L ∈ loci, F ⊆ L

private theorem transversal_card {P : Finset (Finset α)} (sep : PairwiseBlocks P)
    {F : Finset α} (tr : Transversal P F) : F.card = P.card := by
  classical
  induction P using Finset.induction_on generalizing F with
  | empty =>
    have eq : F = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using tr.2 x hx)
    simp [eq]
  | @insert B P new ih =>
    have apart : ∀ C ∈ P, Disjoint B C := fun C hc =>
      sep _ (mem_insert_self ..) _ (mem_insert_of_mem hc) (fun e => new (e ▸ hc))
    obtain ⟨x,xb,t,ht,rfl⟩ := (transversal_cons apart).1 tr
    have out : x ∉ t := disjoint_left.mp (transversal_avoids apart (mem_sections.mp ht)) xb
    have small : PairwiseBlocks P := fun _ h₁ _ h₂ => sep _ (mem_insert_of_mem h₁) _ (mem_insert_of_mem h₂)
    simp [new, out, ih small (mem_sections.mp ht)]

theorem transversal_mem_powersetCard {k : ℕ} {U F : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) (tr : Transversal P F) : F ∈ U.powersetCard k := by
  refine mem_powersetCard.mpr ⟨?_, (transversal_card part.2.2.2.1 tr).trans part.1⟩
  intro x hx
  obtain ⟨B,hB,xb⟩ := tr.2 _ hx
  exact part.2.2.1 B hB xb

theorem decisiveCoverage_iff_noCut {U : Finset α} {loci : Finset (Finset α)} :
    DecisiveCoverage U loci ↔ NoCut 4 U (cover4 U (coveredQuartets U loci)) := by
  constructor
  · intro dec P part
    obtain ⟨F,tr,L,hl,sub⟩ := dec P part
    refine ⟨F,tr, fun h => (mem_sdiff.mp h).2 ?_⟩
    exact mem_filter.mpr ⟨transversal_mem_powersetCard part tr, L, hl, sub⟩
  · intro nc P part
    obtain ⟨F,tr,hn⟩ := nc P part
    have covered : F ∈ coveredQuartets U loci := Classical.byContradiction (fun no =>
      hn (mem_sdiff.mpr ⟨transversal_mem_powersetCard part tr,no⟩))
    exact ⟨F,tr,(mem_filter.mp covered).2⟩

theorem coveredQuartets_subset (U : Finset α) (loci : Finset (Finset α)) :
    coveredQuartets U loci ⊆ U.powersetCard 4 := Finset.filter_subset ..

/-- Taking the quadruples themselves as loci realizes any prescribed quartet coverage. -/
theorem coveredQuartets_eq_self {Q : Finset (Finset α)} {U : Finset α}
    (h : Q ⊆ U.powersetCard 4) : coveredQuartets U Q = Q := by
  ext F
  constructor
  · intro hf
    obtain ⟨sz,L,hl,sub⟩ := mem_filter.mp hf
    have eq : F = L := eq_of_subset_of_card_le sub (by
      rw [(mem_powersetCard.mp (h hl)).2, (mem_powersetCard.mp sz).2])
    exact eq ▸ hl
  · intro hf
    exact mem_filter.mpr ⟨h hf,F,hf,Subset.rfl⟩

/-- Every partition-transversal family is stable. A new vertex can replace
    the unique old representative of its own block. -/
theorem sections_stable {k : ℕ} {U : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) : Stable U (sections P) := by
  intro F hF v hv _
  obtain ⟨B,hB,vb⟩ := part.2.2.2.2 _ hv
  have sep : ∀ C ∈ P.erase B, Disjoint B C := fun C hc =>
    part.2.2.2.1 _ hB _ (mem_of_mem_erase hc) (mem_erase.mp hc).1.symm
  have trFull : Transversal (insert B (P.erase B)) F := by
    rw [Finset.insert_erase hB]
    exact mem_sections.mp hF
  obtain ⟨x,xb,t,ht,rfl⟩ := (transversal_cons sep).1 trFull
  have fresh : x ∉ t := disjoint_left.mp (transversal_avoids sep (mem_sections.mp ht)) xb
  refine ⟨x,mem_insert_self ..,mem_sections.mpr ?_⟩
  rw [erase_insert fresh, ← insert_erase hB]
  exact (transversal_cons sep).2 ⟨v,vb,t,ht,rfl⟩

theorem sections_nonempty {k : ℕ} {U : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) : (sections P).Nonempty := by
  apply Finset.card_pos.mp
  rw [card_sections P part.2.2.2.1]
  exact Finset.prod_pos (fun B hB => card_pos.mpr (part.2.1 B hB))

theorem completes_implies_noCut {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (done : Completes U D) : NoCut k U D := by
  classical
  intro P part
  by_contra! h
  have sub : sections P ⊆ D := fun F hF => h F (mem_sections.mp hF)
  exact completes_iff_no_stable.mp done ⟨_,sub,sections_nonempty part,sections_stable part⟩

end FixingExtremum
