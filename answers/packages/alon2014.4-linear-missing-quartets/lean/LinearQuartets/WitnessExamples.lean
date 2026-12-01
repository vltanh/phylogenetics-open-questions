module
public import LinearQuartets.WitnessMain

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private theorem doubleBlock_none (c : Cell 10) :
    doubleBlockPartial c = none ↔ taxa c ∈ doubleBlockHoles := by
  by_cases h : taxa c ∈ doubleBlockHoles <;> simp [doubleBlockPartial,h]

theorem doubleBlock_witness : WitnessHoles doubleBlockPartial := by
  have h : ∀ H ∈ doubleBlockHoles, ∃ x : Fin 10, x ∉ H ∧
      ∀ K ∈ doubleBlockHoles, 2 ≤ (H ∩ K).card → x ∉ K := by decide +kernel
  intro c hc
  obtain ⟨x,hx,hlocal⟩ := h (taxa c) ((doubleBlock_none c).mp hc)
  exact ⟨x,hx,fun d hd hint => hlocal (taxa d) ((doubleBlock_none d).mp hd) hint⟩

theorem doubleBlock_not_linear : ¬ LinearHoles doubleBlockPartial := by
  intro h
  let a : Cell 10 := ({0,1,2,3} : Finset (Fin 10)).orderEmbOfFin (by decide)
  let b : Cell 10 := ({0,1,2,4} : Finset (Fin 10)).orderEmbOfFin (by decide)
  have ha : taxa a = {0,1,2,3} := by simp [a]
  have hb : taxa b = {0,1,2,4} := by simp [b]
  have hpa : doubleBlockPartial a = none := (doubleBlock_none a).mpr (by simp [ha,doubleBlockHoles])
  have hpb : doubleBlockPartial b = none := (doubleBlock_none b).mpr (by simp [hb,doubleBlockHoles])
  have hne : a ≠ b := by
    intro he
    have hs := congrArg taxa he
    rw [ha,hb] at hs
    exact (by decide : ¬ ({0,1,2,3} : Finset (Fin 10)) = {0,1,2,4}) hs
  have hh := h a b hpa hpb hne
  rw [ha,hb] at hh
  norm_num at hh

theorem doubleBlock_no_common_anchor :
    ∀ x : Fin 10, ∃ c : Cell 10, doubleBlockPartial c = none ∧ x ∈ taxa c := by
  have hc : ∀ H ∈ doubleBlockHoles, H.card = 4 := by decide +kernel
  have hall : ∀ x : Fin 10, ∃ H ∈ doubleBlockHoles, x ∈ H := by decide +kernel
  intro x
  obtain ⟨H,hH,hx⟩ := hall x
  let c : Cell 10 := H.orderEmbOfFin (hc H hH)
  have he : taxa c = H := taxa_order _ _
  exact ⟨c,(doubleBlock_none c).mpr (by simpa only [he] using hH),by simpa only [he] using hx⟩

theorem witness_class_strict :
    WitnessHoles doubleBlockPartial ∧ ¬ LinearHoles doubleBlockPartial ∧
    (∀ x : Fin 10, ∃ c : Cell 10, doubleBlockPartial c = none ∧ x ∈ taxa c) :=
  ⟨doubleBlock_witness,doubleBlock_not_linear,doubleBlock_no_common_anchor⟩

end LinearQuartets
