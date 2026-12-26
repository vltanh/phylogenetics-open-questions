module
public import MixedCompression.Exact
public section
namespace MixedCompression
open Module
variable {K X Y W ι : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private theorem span_le_weights (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y) :
    outputSpan F U ≤ Submodule.span K (Set.range (fun i : A => (g i).w)) := by
  let P := Submodule.span K (Set.range (fun i : A => (g i).w))
  have hP (x : X) (y : Y) : circuit A g x y ∈ P := by
    apply P.sum_mem
    intro i hi
    apply P.smul_mem
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,y⟩,rfl⟩
  have hu := res u y
  have h0 := res 0 y
  simp only [Submodule.coe_zero,zero_add] at h0
  rw [map_add,LinearMap.add_apply] at hu
  have decomp : F (u:X) y = circuit A g ((u:X)+H y) y - circuit A g (H y) y := by
    rw [←hu,←h0]; abel
  change F (u:X) y ∈ P
  rw [decomp]
  exact P.sub_mem (hP _ _) (hP _ _)

/-- An intrinsic sufficient condition with no unknown circuit after compression:
every M-dimensional restriction retains at least L-d independent output directions. -/
theorem saturated_bound [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X)
    (wide : ∀ U : Submodule K X, finrank K U = M →
      S.card ≤ finrank K (outputSpan F U) + (finrank K X-M)) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + (finrank K X-M) ≤ S.card := by
  classical
  obtain ⟨U,H,A,dim,sz,_,res⟩ := eliminate F faithful g S realizes (finrank K X-M) (by omega)
  have hu : finrank K U = M := by omega
  have hdim := Submodule.finrank_mono (span_le_weights F g U H A res)
  have wi := wide U hu
  have lin : LinearIndependent K (fun i : A => (g i).w) := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card A ≤ finrank K (Submodule.span K _)
    rw [Fintype.card_coe]
    omega
  have ind : IndependentWeights A g := by
    intro t ht i hi
    have hsum : ∑ j : A, (t j) • (g j).w = 0 := by
      simpa only [Finset.univ_eq_attach,Finset.sum_attach A (fun i => t i • (g i).w)] using ht
    exact Fintype.linearIndependent_iff.mp lin (fun j : A => t j) hsum ⟨i,hi⟩
  obtain ⟨b,sep,ev,len⟩ := independent_exact F g U H A res ind
  exact ⟨U,b,hu,sep,ev,by omega⟩

end MixedCompression
