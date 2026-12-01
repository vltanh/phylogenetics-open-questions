module
public import LinearQuartets.SmallModels

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

@[simp] theorem cell6Code_cell (i : Fin 15) : cell6Code (cell6 i) = i := by
  fin_cases i <;> decide

@[simp] theorem counterPartial_cell (i : Fin 15) :
    counterPartial (cell6 i) = if i ∈ counterDomain then some (counterValues i) else none := by
  simp [counterPartial]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem counter_all_triples :
    ∀ a ∈ counterDomain, ∀ b ∈ counterDomain, ∀ c ∈ counterDomain,
      ∃ r : Fin 105, sixRows r a = counterValues a ∧
        sixRows r b = counterValues b ∧ sixRows r c = counterValues c := by decide +kernel

theorem counter_threeCompatible : ThreeCompatible counterPartial := by
  intro a b c x y z ha hb hc
  have hia : index6 a ∈ counterDomain ∧ counterValues (index6 a) = x := by
    rw [← cell6_index a,counterPartial_cell] at ha
    split_ifs at ha with hi
    · exact ⟨hi,Option.some.inj ha⟩
    · contradiction
  have hib : index6 b ∈ counterDomain ∧ counterValues (index6 b) = y := by
    rw [← cell6_index b,counterPartial_cell] at hb
    split_ifs at hb with hi
    · exact ⟨hi,Option.some.inj hb⟩
    · contradiction
  have hic : index6 c ∈ counterDomain ∧ counterValues (index6 c) = z := by
    rw [← cell6_index c,counterPartial_cell] at hc
    split_ifs at hc with hi
    · exact ⟨hi,Option.some.inj hc⟩
    · contradiction
  obtain ⟨r,hr⟩ := counter_all_triples _ hia.1 _ hib.1 _ hic.1
  exact ⟨ofRow6 r,ofRow6_treeLike r,hr.1.trans hia.2,
    hr.2.1.trans hib.2,hr.2.2.trans hic.2⟩

theorem counter_not_compatible : ¬ ∃ Q : System 6, TreeLike Q ∧ Extends Q counterPartial := by
  rintro ⟨Q,hQ,heQ⟩
  obtain ⟨r,hr⟩ := treeLike6_classification Q hQ
  apply sharp_counterexample.2
  refine ⟨r,?_⟩
  intro i hi
  have hp : counterPartial (cell6 i) = some (counterValues i) := by simp [hi]
  exact (hr i).symm.trans (heQ _ _ hp)

theorem counter_missing_supports (c : Cell 6) :
    counterPartial c = none ↔ c = cell6 0 ∨ c = cell6 5 := by
  rw [← cell6_index c,counterPartial_cell]
  have hi : ∀ i : Fin 15,
      (if i ∈ counterDomain then some (counterValues i) else none) = none ↔
        cell6 i = cell6 0 ∨ cell6 i = cell6 5 := by decide +kernel
  exact hi _

theorem counter_overlap_two : (taxa (cell6 0) ∩ taxa (cell6 5)).card = 2 := by decide

/-- The overlap-one hypothesis cannot be relaxed to overlap-two. -/
theorem overlap_two_counterexample :
    ThreeCompatible counterPartial ∧
    (¬ ∃ Q : System 6, TreeLike Q ∧ Extends Q counterPartial) ∧
    (∀ c, counterPartial c = none ↔ c = cell6 0 ∨ c = cell6 5) ∧
    (taxa (cell6 0) ∩ taxa (cell6 5)).card = 2 :=
  ⟨counter_threeCompatible,counter_not_compatible,counter_missing_supports,counter_overlap_two⟩

end LinearQuartets
