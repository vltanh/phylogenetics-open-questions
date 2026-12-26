module
public import SparseSplits.Frontier
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

private lemma minimal_witness {ι : Type} (A : Finset (Finset ι)) (U : Finset ι) :
    (∃ s ∈ minimal A, s ⊆ U) ↔ ∃ s ∈ A, s ⊆ U := by
  constructor
  · rintro ⟨s,hs,le⟩
    exact ⟨s,(mem_filter.mp hs).1,le⟩
  · rintro ⟨s,hs,le⟩
    let D := A.filter fun d => d ⊆ U
    have nonempty : D.Nonempty := ⟨s,mem_filter.mpr ⟨hs,le⟩⟩
    obtain ⟨d,hd,best⟩ := exists_min_image D card nonempty
    obtain ⟨hdA,sub⟩ := mem_filter.mp hd
    refine ⟨d,mem_filter.mpr ⟨hdA,?_⟩,sub⟩
    intro t ht lt
    have htD : t ∈ D := mem_filter.mpr ⟨ht,Subset.trans lt.1 sub⟩
    exact (card_lt_card lt).not_ge (best t htD)

private lemma extension_witness {ι : Type} [Fintype ι] {n m : ℕ}
    (N : Candidate n) (π : Groups n m ι) (X : Alignment n m)
    (j : Fin m) (D : Finset (Finset ι)) (U : Finset ι) :
    (∃ s ∈ extendSets N π X j D, s ⊆ U) ↔
    (∃ d ∈ D, d ⊆ U) ∧ ∃ y, N.2.displays y ∧ charge π X j y ⊆ U := by
  constructor
  · rintro ⟨s,hs,sub⟩
    obtain ⟨d,hd,image⟩ := mem_biUnion.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp image
    obtain ⟨left,right⟩ := union_subset_iff.mp sub
    exact ⟨⟨d,hd,left⟩,y,(mem_filter.mp hy).2,right⟩
  · rintro ⟨⟨d,hd,left⟩,y,hy,right⟩
    refine ⟨d ∪ charge π X j y,mem_biUnion.mpr ⟨d,hd,?_⟩,union_subset_iff.mpr ⟨left,right⟩⟩
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩

private lemma search_witness {ι : Type} [Fintype ι] {n m : ℕ}
    (N : Candidate n) (π : Groups n m ι) (X : Alignment n m) (js : List (Fin m))
    (U : Finset ι) :
    (∃ s ∈ search N π X js, s ⊆ U) ↔
    ∀ j ∈ js, ∃ y, N.2.displays y ∧ charge π X j y ⊆ U := by
  induction js using List.reverseRecOn with
  | nil => simp [search]
  | append_singleton js j ih =>
    have step : search N π X (js ++ [j]) =
        minimal (extendSets N π X j (search N π X js)) := by simp [search]
    rw [step, minimal_witness, extension_witness, ih]
    constructor
    · rintro ⟨prev,last⟩ k hk
      rcases List.mem_append.mp hk with h | h
      · exact prev k h
      · rwa [List.mem_singleton.mp h]
    · intro all
      exact ⟨fun k hk => all k (List.mem_append.mpr (.inl hk)), all j (by simp)⟩

theorem search_spec {ι : Type} [Fintype ι] {n m : ℕ}
    (N : Candidate n) (π : Groups n m ι) (X : Alignment n m) (b : ℕ) :
    N.fits π X b ↔ ∃ s ∈ search N π X univ.toList, s.card ≤ b := by
  constructor
  · rintro ⟨Y,hy,le⟩
    have ok : ∀ j ∈ univ.toList, ∃ y, N.2.displays y ∧ charge π X j y ⊆ conflicts π X Y := by
      intro j _
      refine ⟨Y j,hy j,?_⟩
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,j,(mem_filter.mp ha).2⟩
    obtain ⟨s,hs,sub⟩ := (search_witness N π X univ.toList _).mpr ok
    exact ⟨s,hs,(card_le_card sub).trans le⟩
  · rintro ⟨s,hs,le⟩
    have ok := (search_witness N π X univ.toList s).mp ⟨s,hs,Subset.rfl⟩
    choose Y hy sub using fun j => ok j (by simp)
    refine ⟨Y,hy,(card_le_card ?_).trans le⟩
    intro a ha
    obtain ⟨j,hj⟩ := (mem_filter.mp ha).2
    exact sub j (mem_filter.mpr ⟨mem_univ _,hj⟩)

end SparseSplits
