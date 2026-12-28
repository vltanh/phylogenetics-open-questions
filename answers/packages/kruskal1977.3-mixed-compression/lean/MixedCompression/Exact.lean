module
public import MixedCompression.Residual
public section
namespace MixedCompression
open Module
variable {K X Y W ι : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

private theorem prod_zero (a c : X →ₗ[K] K) (h : ∀ x, a x * c x = 0) :
    a = 0 ∨ c = 0 := by
  by_contra! neg
  obtain ⟨p,hp⟩ : ∃ x, a x ≠ 0 := by
    by_contra! no; apply neg.1; ext x; exact no x
  obtain ⟨q,hq⟩ : ∃ x, c x ≠ 0 := by
    by_contra! no; apply neg.2; ext x; exact no x
  have cp := (mul_eq_zero.mp (h p)).resolve_left hp
  have aq := (mul_eq_zero.mp (h q)).resolve_right hq
  simpa [cp,aq,hp,hq] using h (p+q)

/-- If the surviving output weights are independent, the zero pure-left quadratic
component forces a zero left factor at every gate, and the original saving follows. -/
theorem independent_exact (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y)
    (ind : IndependentWeights A g) :
    ∃ b : List (Gate K U Y W), Separated b ∧
      (∀ (u : U) y, F (u:X) y = evalList b u y) ∧ b.length ≤ A.card := by
  classical
  obtain ⟨b,sep,ev,_,short⟩ := residual F g U H A res
  refine ⟨b,sep,ev,short ?_⟩
  intro i hi
  have each (u : U) : (g i).a u * (g i).c u = 0 := by
    apply ind (fun i => (g i).a u * (g i).c u) _ i hi
    have z := res u 0
    simpa [circuit,Gate.eval] using z.symm
  rcases prod_zero ((g i).a.comp U.subtype) ((g i).c.comp U.subtype) each with ha | hc
  · exact Or.inl ⟨0,by simpa [Gate.restrict] using ha⟩
  · exact Or.inr ⟨0,by simpa [Gate.restrict] using hc⟩

/-- The proposed inequality holds for compression to one first-mode variable over a field. -/
theorem one_row [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (nonzero : 1 ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = 1 ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + (finrank K X-1) ≤ S.card := by
  obtain ⟨U,H,A,dim,sz,_,res⟩ := eliminate F faithful g S realizes (finrank K X-1) (by omega)
  have hu : finrank K U = 1 := by omega
  obtain ⟨b,sep,ev,_,short⟩ := residual F g U H A res
  have small := short (by
    intro i _
    let f := (g i).restrict U H
    change (∃ t : K, f.a = t • f.c) ∨ ∃ t : K, f.c = t • f.a
    by_cases ha : f.a = 0
    · exact Or.inl ⟨0,by simp [ha]⟩
    · have dual_one : finrank K (Module.Dual K U) = 1 := by simpa using hu
      obtain ⟨t,eq⟩ := (finrank_eq_one_iff_of_ne_zero' f.a ha).mp dual_one f.c
      exact Or.inr ⟨t,eq.symm⟩)
  exact ⟨U,b,hu,sep,ev,by omega⟩

end MixedCompression
