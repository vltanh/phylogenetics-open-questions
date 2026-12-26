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
      change ((j : J) → Matrix B B K × Params B K (children j)) at θ
      change ((j : J) × (children j).Leaves) → B at x
      change (∏ j, ∑ s, (θ j).1 (g b) s *
        (children j).conditional (θ j).2 s (fun l => g (x ⟨j,l⟩))) = _
      apply Finset.prod_congr rfl
      intro j hj
      calc
        _ = ∑ s, (θ j).1 (g b) (g s) *
            (children j).conditional (θ j).2 (g s) (fun l => g (x ⟨j,l⟩)) :=
          (Equiv.sum_comp g _).symm
        _ = ∑ s, (θ j).1 b s * (children j).conditional (θ j).2 s
            (fun l => x ⟨j,l⟩) := by
          apply Finset.sum_congr rfl
          intro s hs
          have hcond := ih j (θ j).2 (hθ j).2 s (fun l => x ⟨j,l⟩)
          change (children j).conditional (θ j).2 (g s) (fun l => g (x ⟨j,l⟩)) =
            (children j).conditional (θ j).2 s (fun l => x ⟨j,l⟩) at hcond
          exact congrArg₂ (· * ·) ((hθ j).1 g hg b s) hcond

theorem distribution_invariant {I : Type} (G : Subgroup (Equiv.Perm B))
    (T : Tree) (e : T.Leaves ≃ I) (π : B → K) (θ : T.Params B K)
    (hπ : VectorInvariant G π) (hθ : T.InvariantParams G θ) :
    TensorInvariant G (T.distribution e π θ) := by
  intro g hg x
  calc
    _ = ∑ b, π (g b) * T.conditional θ (g b) (g ∘ (x ∘ e)) :=
      (Equiv.sum_comp g _).symm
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
  | leaf =>
      change Unit → B at x
      have he : (∀ l : Unit, b = x l) ↔ b = x () := by
        exact ⟨fun h => h (), fun h l => by cases l; exact h⟩
      change (if b = x () then 1 else 0) = (if ∀ l : Unit, b = x l then 1 else 0)
      simp only [he]
  | node J fin children ih =>
      letI := fin
      change ((j : J) × (children j).Leaves) → B at x
      change (∏ j, ∑ s, (if b = s then (1 : K) else 0) *
        (children j).conditional (children j).identityParams s (fun l => x ⟨j,l⟩)) =
          (if ∀ l : (j : J) × (children j).Leaves, b = x l then 1 else 0)
      have hs j : (∑ s, (if b = s then (1 : K) else 0) *
          (children j).conditional (children j).identityParams s (fun l => x ⟨j,l⟩)) =
          (if ∀ l, b = x ⟨j,l⟩ then 1 else 0) := by
        calc
          _ = (children j).conditional (children j).identityParams b (fun l => x ⟨j,l⟩) := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro s _ hsb
              simp [Ne.symm hsb]
            · simp
          _ = _ := ih j (fun l => x ⟨j,l⟩)
      simp_rw [hs]
      have he : (∀ j l, b = x ⟨j,l⟩) ↔ ∀ l : (j : J) × (children j).Leaves, b = x l :=
        ⟨fun h l => h l.1 l.2, fun h j l => h ⟨j,l⟩⟩
      by_cases h : ∀ j l, b = x ⟨j,l⟩
      · calc
          _ = ∏ _j : J, (1 : K) := Finset.prod_congr rfl (fun j _ => ite_eq_left (h j))
          _ = 1 := Finset.prod_const_one
          _ = _ := (ite_eq_left (he.mp h)).symm
      · have he' : ¬∀ l : (j : J) × (children j).Leaves, b = x l := fun hh => h (he.mpr hh)
        obtain ⟨j, hj⟩ := not_forall.mp h
        trans (0 : K)
        · apply Finset.prod_eq_zero (Finset.mem_univ j)
          exact ite_eq_right hj
        · exact (ite_eq_right he').symm

theorem proper_edge_bound (T : Tree) (hT : T.Proper) :
    T.edgeCount + 2 ≤ 2 * Fintype.card T.Leaves := by
  induction T with
  | leaf =>
      let e : Tree.leaf.Leaves ≃ Unit := Equiv.refl Unit
      have hcard : Fintype.card Tree.leaf.Leaves = 1 :=
        (Fintype.card_congr e).trans (Fintype.card_unique)
      simp [edgeCount, hcard]
  | node J fin children ih =>
      letI := fin
      letI := hT.1
      have hj : 2 ≤ Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => ih j (hT.2 j))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Finset.mul_sum] at hsum
      have hc : Fintype.card (Tree.node J fin children).Leaves =
          ∑ j, Fintype.card (children j).Leaves :=
        (Fintype.card_congr (Equiv.refl ((j : J) × (children j).Leaves))).trans Fintype.card_sigma
      rw [hc]
      simp only [edgeCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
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
