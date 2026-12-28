module

public import FoldingGap.FigLower

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


def bGate : input.Gate := ⟨1,by rw [sites]; decide⟩
def dGate : input.Gate := ⟨3,by rw [sites]; decide⟩
def b : input.Code := .joint bGate
def d : input.Code := .joint dGate
def trunk (i : Id) (h : i.val < 4) : input.Code := .node ⟨i,(range i).mpr h⟩

theorem bridge : together input.network b d := by
  let r := trunk 0 (by decide)
  let x := trunk 1 (by decide)
  let y := trunk 2 (by decide)
  let z := trunk 3 (by decide)
  have b_eq : input.gate 1 = b := by
    rw [Gene.gate,dite_eq_left (show 2 ≤ input.d 1 from bGate.property)]; rfl
  have d_eq : input.gate 3 = d := by
    rw [Gene.gate,dite_eq_left (show 2 ≤ input.d 3 from dGate.property)]; rfl
  have yb : Arc input.network y b := by
    rw [← b_eq]
    exact (input.exposed _ _).mpr (Or.inl (by decide))
  have yd : Arc input.network y d := by
    rw [← d_eq]
    exact (input.exposed _ _).mpr (Or.inl (by decide))
  have xb : Arc input.network x b := by
    rw [← b_eq]
    exact (input.exposed _ _).mpr (Or.inl (by decide))
  have zd : Arc input.network z d := by
    rw [← d_eq]
    exact (input.exposed _ _).mpr (Or.inr ⟨4,by decide,rfl⟩)
  have rx : Arc input.network r x := (input.internal _ _).mpr (by decide)
  have rz : Arc input.network r z := (input.internal _ _).mpr (by decide)
  intro w bw dw
  by_cases yw : y = w
  · subst w
    have xy : x ≠ y := by simp [x,y,trunk]
    have ry : r ≠ y := by simp [r,y,trunk]
    have zy : z ≠ y := by simp [z,y,trunk]
    exact (((Relation.ReflTransGen.single ⟨bw,xy,Or.inr xb⟩).tail
      ⟨xy,ry,Or.inr rx⟩).tail ⟨ry,zy,Or.inl rz⟩).tail ⟨zy,dw,Or.inl zd⟩
  · exact (Relation.ReflTransGen.single ⟨bw,yw,Or.inr yb⟩).tail ⟨yw,dw,Or.inl yd⟩

theorem block : level input.network = 2 := by
  have pair : b ≠ d := fun h => (by decide : (1 : Tax) ≠ 3)
    (congrArg Subtype.val (Gene.Code.joint.inj h))
  have q : commonBlock input.network {b,d} := by
    constructor
    · intro v hv
      rw [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (good.hybrid_iff _).mpr ⟨bGate,rfl⟩
      · exact (good.hybrid_iff _).mpr ⟨dGate,rfl⟩
    · intro u hu v hv
      rw [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact fun _ _ _ => .refl
      · exact bridge
      · intro z dz bz
        have p := bridge z bz dz
        generalize (b : input.Code) = i, (d : input.Code) = j at p ⊢
        induction p with
        | refl => exact .refl
        | tail _ h ih => exact ih.head ⟨h.2.1,h.1,h.2.2.symm⟩
      · exact fun _ _ _ => .refl
  have lower : ({b,d} : Finset input.Code).card ≤ level input.network :=
    le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,q⟩)
  rw [card_pair pair] at lower
  exact le_antisymm ((Valid.upper_level input.network).trans_eq shape.1) lower

theorem fold_cost : costs input.network = ⟨2,2,4,12,13,2⟩ := by
  obtain ⟨h,r,t⟩ := shape
  have e := good.valid.total_arcs
  have v := good.valid.total_vertices
  rw [show Fintype.card Tax = 5 by decide] at v
  simp only [costs,block,Costs.mk.injEq,and_true]
  omega

theorem figure_six :
    input.Good ∧ input.well ∧ Valid input.network ∧ Reconciles input input.network ∧
    costs input.network = ⟨2,2,4,12,13,2⟩ ∧
    Valid host ∧ Terminal host ∧ Reconciles input host ∧ costs host = ⟨1,1,3,10,10,1⟩ ∧
    ∀ (V : Type) [Fintype V] (N : Graph V Tax), Valid N → Reconciles input N →
      costs host ≤ costs N :=
  ⟨good,well,good.valid,good.reconciles well,fold_cost,
    good_host,terminal_host,⟨_,fits⟩,host_cost,fun _ _ _ => lower⟩


end Figure

end FoldingGap
