import YoungMixtures.Main

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

namespace Tree
variable {B K : Type} [Fintype B] [CommSemiring K]

set_option maxHeartbeats 1500000 in
theorem conditional_total (T : Tree) (θ : T.Params B K)
    (hθ : T.StochasticParams θ) (b : B) :
    ∑ x : T.Leaves → B, T.conditional θ b x = 1 := by
  induction T generalizing b with
  | leaf =>
      let e : (Tree.leaf.Leaves → B) ≃ B :=
        ⟨fun x => x (),fun b _ => b,
          by intro x; funext u; change Unit at u; cases u; rfl,by intro b; rfl⟩
      let f (s : B) : K := if b = s then 1 else 0
      calc
        _ = ∑ x : Tree.leaf.Leaves → B, f (e x) := rfl
        _ = ∑ s : B, f s := Equiv.sum_comp e f
        _ = 1 := by simp [f]
  | node J fin children ih =>
      letI := fin
      change ((j : J) → Matrix B B K × Params B K (children j)) at θ
      let E : ((Tree.node J fin children).Leaves → B) ≃ ∀ j, (children j).Leaves → B :=
        Equiv.piCurry (fun (j : J) (_ : (children j).Leaves) => B)
      let F (j : J) (x : (children j).Leaves → B) : K :=
        ∑ s, (θ j).1 b s * (children j).conditional (θ j).2 s x
      calc
        _ = ∑ x : (Tree.node J fin children).Leaves → B, ∏ j, F j (E x j) := rfl
        _ = ∑ xs : ∀ j, (children j).Leaves → B, ∏ j, F j (xs j) :=
          Equiv.sum_comp E (fun xs => ∏ j, F j (xs j))
        _ = ∏ j, ∑ x : (children j).Leaves → B, F j x := (Fintype.prod_sum F).symm
        _ = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          unfold F
          rw [Finset.sum_comm]
          have hm : ∀ s : B, ∑ x : (children j).Leaves → B, (children j).conditional (θ j).2 s x = 1 :=
            ih j (θ j).2 (hθ j).2
          simp_rw [← Finset.mul_sum, hm, mul_one]
          exact (hθ j).1 b

theorem distribution_total {I : Type} [Fintype I] (T : Tree) (e : T.Leaves ≃ I)
    (π : B → K) (θ : T.Params B K) (hπ : ∑ b, π b = 1)
    (hθ : T.StochasticParams θ) : ∑ x : I → B, T.distribution e π θ x = 1 := by
  let E : (I → B) ≃ (T.Leaves → B) :=
    ⟨fun x => x ∘ e,fun y => y ∘ e.symm,
      by intro x; funext i; simp,
      by intro y; funext l; simp⟩
  unfold distribution
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have htotal (b : B) : (∑ x : I → B, T.conditional θ b (x ∘ e)) = 1 := by
    exact (Equiv.sum_comp E (fun y => T.conditional θ b y)).trans (T.conditional_total θ hθ b)
  simp_rw [htotal, mul_one]
  exact hπ

end Tree

section Mass
variable {B I K : Type} [Fintype B] [Fintype I] [Field K]


theorem Model.mass_spectrum {G : Subgroup (Equiv.Perm B)} (M : Model B I K G) :
    mass M.spectrum = 1 :=
  M.tree.distribution_total M.labels M.root M.params M.root_total M.params_stochastic

theorem positiveGenerator_mass {G : Subgroup (Equiv.Perm B)} {f : Tensor B I ℝ}
    (hf : PositiveGenerator G f) : mass f = 1 := by
  obtain ⟨T,e,π,θ,hT,hπ,hθ,hpos,hnorm,hmat,hsto,rfl⟩ := hf
  exact T.distribution_total e π θ hnorm hsto

end Mass

/-- Exact affine-hull characterization; it does not assert a convex-mixture result. -/
theorem young_positive_affine {B C I : Type} [Fintype B] [Nonempty B]
    [Fintype C] [Fintype I] [Nonempty I] (color : B → C) (f : Tensor B I ℝ) :
    PositiveAffineCombination (youngGroup color) f ↔
      TensorInvariant (youngGroup color) f ∧ mass f = 1 := by
  constructor
  · rintro ⟨n,a,p,hp,ha,rfl⟩
    refine ⟨?_,?_⟩
    · apply positiveSpan_le_fixedSpace
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hp i))
    · have hm : ∀ i, mass (p i) = 1 := fun i => positiveGenerator_mass (hp i)
      simpa only [map_sum, map_smul, smul_eq_mul, hm, mul_one] using ha
  · rintro ⟨hf,hm⟩
    have hs : f ∈ positiveSpan (youngGroup color) := by
      rw [young_positiveSpan_eq_fixedSpace]
      exact hf
    obtain ⟨n,a,p,hp⟩ := Submodule.mem_span_set'.mp hs
    refine ⟨n,a,fun i => (p i).val,fun i => (p i).property,?_,hp⟩
    have h := congrArg (mass (B := B) (I := I) (K := ℝ)) hp
    have hpm : ∀ i, mass (p i).val = 1 := fun i => positiveGenerator_mass (p i).property
    simpa only [map_sum, map_smul, smul_eq_mul, hpm, mul_one, hm] using h

end YoungMixtures
