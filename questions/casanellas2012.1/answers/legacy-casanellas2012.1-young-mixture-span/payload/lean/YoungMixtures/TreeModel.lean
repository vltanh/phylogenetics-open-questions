import YoungMixtures.Defs

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

variable {B K : Type} [Fintype B]

section Semiring
variable [CommSemiring K]

theorem prod_indicator {J : Type} [Fintype J] (P : J → Prop) :
    (∏ j, if P j then (1 : K) else 0) = if ∀ j, P j then 1 else 0 := by
  by_cases h : ∀ j, P j
  · simp [h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

namespace Tree

theorem conditional_invariant (G : Subgroup (Equiv.Perm B)) (T : Tree)
    (θ : T.Params B K) (hθ : T.InvariantParams G θ)
    (g : Equiv.Perm B) (hg : g ∈ G) (b : B) (x : T.Leaves → B) :
    T.conditional θ (g b) (g ∘ x) = T.conditional θ b x := by
  induction T generalizing b with
  | leaf => simp [conditional, Function.comp_def]
  | node J fin children ih =>
      letI := fin
      change (∏ j, ∑ s, (θ j).1 (g b) s *
        (children j).conditional (θ j).2 s (fun l => g (x ⟨j,l⟩))) = _
      apply Finset.prod_congr rfl
      intro j hj
      calc
        _ = ∑ s, (θ j).1 (g b) (g s) *
            (children j).conditional (θ j).2 (g s) (fun l => g (x ⟨j,l⟩)) :=
          (g.sum_comp _).symm
        _ = ∑ s, (θ j).1 b s * (children j).conditional (θ j).2 s
            (fun l => x ⟨j,l⟩) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [(hθ j).1 g hg b s, ih j (θ j).2 (hθ j).2 s (fun l => x ⟨j,l⟩)]

theorem distribution_invariant {I : Type} (G : Subgroup (Equiv.Perm B))
    (T : Tree) (e : T.Leaves ≃ I) (π : B → K) (θ : T.Params B K)
    (hπ : VectorInvariant G π) (hθ : T.InvariantParams G θ) :
    TensorInvariant G (T.distribution e π θ) := by
  intro g hg x
  calc
    _ = ∑ b, π (g b) * T.conditional θ (g b) (g ∘ (x ∘ e)) :=
      (g.sum_comp _).symm
    _ = ∑ b, π b * T.conditional θ b (x ∘ e) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [hπ g hg b, conditional_invariant G T θ hθ g hg b (x ∘ e)]
    _ = _ := rfl

theorem identityParams_invariant (G : Subgroup (Equiv.Perm B)) (T : Tree) :
    T.InvariantParams (K := K) G T.identityParams := by
  induction T with
  | leaf => trivial
  | node J fin children ih =>
      intro j
      refine ⟨?_,ih j⟩
      intro g hg b s
      simp [identityParams]

theorem identityParams_stochastic (T : Tree) : T.StochasticParams (B := B) (K := K) T.identityParams := by
  induction T with
  | leaf => trivial
  | node J fin children ih =>
      intro j
      refine ⟨?_,ih j⟩
      intro b
      simp [identityParams]

theorem identityParams_conditional (T : Tree) (b : B) (x : T.Leaves → B) :
    T.conditional (K := K) T.identityParams b x = if ∀ l, b = x l then 1 else 0 := by
  induction T with
  | leaf => simp [conditional]
  | node J fin children ih =>
      letI := fin
      change (∏ j, ∑ s, (if b = s then (1 : K) else 0) *
        (children j).conditional (children j).identityParams s (fun l => x ⟨j,l⟩)) = _
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp_rw [ih]
      rw [prod_indicator]
      simp only [Sigma.forall]

theorem proper_edge_bound (T : Tree) (hT : T.Proper) :
    T.edgeCount + 2 ≤ 2 * Fintype.card T.Leaves := by
  induction T with
  | leaf => simp [edgeCount, Leaves]
  | node J fin children ih =>
      letI := fin
      letI := hT.1
      have hj : 2 ≤ Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => ih j (hT.2 j))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Finset.mul_sum] at hsum
      change (∑ j, (children j).edgeCount + 1) + 2 ≤ _
      simp only [Leaves, Fintype.card_sigma, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega

end Tree

end Semiring

section Field
variable [Field K]

theorem mixtureSpan_le_fixedSpace {I : Type} (G : Subgroup (Equiv.Perm B)) :
    mixtureSpan (I := I) (K := K) G ≤ fixedSpace G := by
  apply Submodule.span_le.mpr
  rintro p ⟨T,e,π,θ,hT,hπ,hθ,rfl⟩
  exact T.distribution_invariant G e π θ hπ hθ

theorem positiveSpan_le_fixedSpace {I : Type} (G : Subgroup (Equiv.Perm B)) :
    positiveSpan (I := I) G ≤ fixedSpace G := by
  apply Submodule.span_le.mpr
  rintro p ⟨T,e,π,θ,hT,hπ,hθ,hpos,hnorm,hmat,hsto,rfl⟩
  exact T.distribution_invariant G e π θ hπ hθ

end Field

end YoungMixtures
