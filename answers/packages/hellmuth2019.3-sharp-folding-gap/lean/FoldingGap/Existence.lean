module

public import FoldingGap.Sharp

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

private abbrev VectorCost := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def vector (x : Costs) : VectorCost := (x.h,x.r,x.t,x.v,x.e,x.l)
private def decode (x : VectorCost) : Costs :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩

theorem finite_basis (s : Set Costs) :
    ∃ u : Set Costs, u.Finite ∧ u ⊆ s ∧
      (∀ x ∈ s, ∃ y ∈ u, y ≤ x) ∧
      (∀ y ∈ u, ∀ x ∈ s, x ≤ y → y = x) := by
  let A := vector '' s
  let B := {x | Minimal (· ∈ A) x}
  have small : B.Finite :=
    (setOfPred_minimal_antichain (· ∈ A)).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE B)
  refine ⟨decode '' B,small.image _,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hy.1
    exact hx
  · intro x hx
    obtain ⟨y,le,h⟩ := (Set.isPWO_of_wellQuasiOrderedLE A).exists_le_minimal
      (Set.mem_image_of_mem vector hx)
    exact ⟨_,⟨y,h,rfl⟩,le⟩
  · rintro _ ⟨y,hy,rfl⟩ x hx le
    have lb : vector x ≤ y := le
    have eq := le_antisymm (hy.2 (Set.mem_image_of_mem vector hx) lb) lb
    exact congrArg decode eq

theorem optimum_exists {I S : Type} [Fintype I] [Fintype S]
    {T : Gene I S} (g : T.Good) (well : T.well) (m : Mode) (c : Costs → ℝ)
    (inc : ∀ x y : Costs, x ≤ y → c x ≤ c y) :
    ∃ (V : Type) (_ : Fintype V) (N : Graph V S), Optimal m c T N := by
  let A := {x | ∃ (V : Type) (_ : Fintype V) (N : Graph V S), Admits m T N ∧ costs N = x}
  obtain ⟨u,fin,sub,each,_⟩ := finite_basis A
  have mem : costs T.network ∈ A := ⟨_,inferInstance,_,available g well m,rfl⟩
  obtain ⟨x,hx,_⟩ := each _ mem
  obtain ⟨y,hy,best⟩ := exists_min_image fin.toFinset c ⟨x,fin.mem_toFinset.mpr hx⟩
  obtain ⟨V,inst,N,ok,rfl⟩ := sub (fin.mem_toFinset.mp hy)
  refine ⟨V,inst,N,ok,?_⟩
  intro W instW M accepted
  obtain ⟨z,hz,le⟩ := each (costs M) ⟨W,instW,M,accepted,rfl⟩
  exact (best z (fin.mem_toFinset.mpr hz)).trans (inc _ _ le)

end FoldingGap
