module

public import SpectralRecovery.Trials

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

namespace Cover

variable {E F I : Type} [Fintype E] [Fintype F] [Fintype I]
variable {G : Layers E} (C : Cover G I) (H : Layers F)

private lemma as_power (L k : I → ℕ) :
    C.trials H (L+k) = powers (C.vector H) (fun f => ∏ i, C.vector H f i ^ L i) k := by
  unfold trials powers transform
  simp [pow_add,prod_mul_distrib]

omit [Fintype I] in
private lemma width (i : I) : (univ.image (fun f => C.vector H f i)).card ≤ (Fintype.card F)^2 := by
  let flat : F × F → ℝ := fun p => H.transition p.1 p.2
  have h : univ.image (fun f => C.vector H f i) ⊆ univ.image flat := by
    intro v hv
    obtain ⟨f,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(f.val (C.src i),f.val (C.dst i)),mem_univ _,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [sq]))

private def target (i : I) := G.transition (C.src i) (C.dst i)

private lemma nonzero (L : I → ℕ) :
    coefficient (C.vector G) (fun f => ∏ i, C.vector G f i ^ L i) C.target ≠ 0 := by
  let e : Placement G G := ⟨id, Function.injective_id,
    ⟨fun _ => rfl,fun _ _ h => h⟩, fun _ => rfl⟩
  let fiber := univ.filter (fun f => C.vector G f = C.target)
  have hm : e ∈ fiber := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have h : coefficient (C.vector G) (fun f => ∏ i, C.vector G f i ^ L i) C.target =
      ∑ _f ∈ fiber, ∏ i, C.target i ^ L i := by
    unfold coefficient fiber
    rw [← sum_filter]
    apply sum_congr rfl
    intro f hf
    rw [(mem_filter.mp hf).2]
  rw [h,sum_const,nsmul_eq_mul]
  apply mul_ne_zero
  · exact_mod_cast (card_pos.mpr ⟨e,hm⟩).ne'
  apply prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ ((C.full _ _).mpr ⟨i,rfl,rfl⟩)

/-- `thm:transitions` Varying the packet multiplicities identifies a placement preserving every occupied transition. -/
theorem matched_transitions (K : ℕ) (L : I → ℕ) (hk : 0 < K)
    (bound : (Fintype.card E)^2 + (Fintype.card F)^2 ≤ K) (h : C.Observed H K L) :
    C.Carries H := by
  have powEq (k : I → ℕ) (h₀ : ∀ i, k i < K) : C.trials G (L+k) = C.trials H (L+k) := by
    obtain ⟨P,fi,ord,A,hA⟩ := h k h₀
    exact A.observed_trials H hA
  simp_rw [C.as_power] at powEq
  have widthBound (i : I) :
      (univ.image (fun f => C.vector G f i) ∪ univ.image (fun f => C.vector H f i)).card ≤ K :=
    (card_union_le _ _).trans ((Nat.add_le_add (C.width G i) (C.width H i)).trans bound)
  have eq := power_coefficients _ _ _ _ C.target K hk widthBound powEq
  apply Classical.byContradiction
  intro bad
  apply C.nonzero L
  rw [eq]
  apply sum_eq_zero
  intro f _
  exact ite_eq_right (fun he => bad ⟨f, fun i => congrFun he i⟩)

end Cover

end
end SpectralRecovery.Packets
