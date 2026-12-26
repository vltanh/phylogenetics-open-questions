import CompatibleEdges.Defs

universe u v w z
namespace CompatibleEdges

section RowEquivalence
variable {I : Type z} {A : Type v} {a b c : I → A}

theorem sameRows_refl (a : I → A) : SameRows a a :=
  ⟨Equiv.refl I, fun _ => rfl⟩

theorem sameRows_symm (h : SameRows a b) : SameRows b a := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ.symm, fun i => by simpa using (hσ (σ.symm i)).symm⟩

theorem sameRows_trans (h₁ : SameRows a b) (h₂ : SameRows b c) : SameRows a c := by
  rcases h₁ with ⟨σ, hσ⟩
  rcases h₂ with ⟨τ, hτ⟩
  exact ⟨τ.trans σ, fun i => (hσ (τ i)).trans (hτ i)⟩

theorem sameRows_reindex (a : I → A) (σ : Equiv.Perm I) :
    SameRows a (fun i => a (σ i)) := ⟨σ, fun _ => rfl⟩

/-- `SameRows` is exactly equality of all cell multiplicities. -/
theorem sameRows_iff_counts [Fintype I] [DecidableEq A] :
    SameRows a b ↔ ∀ x : A,
      Fintype.card {i : I // a i = x} = Fintype.card {i : I // b i = x} := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ x
    let e : {i : I // b i = x} ≃ {i : I // a i = x} :=
      { toFun := fun i => ⟨σ i.1, (hσ i.1).trans i.2⟩
        invFun := fun i => ⟨σ.symm i.1, by
          calc
            b (σ.symm i.1) = a (σ (σ.symm i.1)) := (hσ (σ.symm i.1)).symm
            _ = a i.1 := by rw [σ.apply_symm_apply]
            _ = x := i.2⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    exact (Fintype.card_congr e).symm
  · intro h
    let e : ∀ x : A, {i : I // b i = x} ≃ {i : I // a i = x} :=
      fun x => Fintype.equivOfCardEq (h x).symm
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
end RowEquivalence

section Margins
variable {L : Type u} {A : Type v} {I : Type z}

mutual
  theorem marginsT_refl (t : Tree L) (a : I → TConfig A t) : MarginsT t a a := by
    cases t with
    | node l f => exact ⟨sameRows_refl _, marginsF_refl f _⟩
  theorem marginsF_refl (f : Forest L) (a : I → FConfig A f) : MarginsF f a a := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_refl t _, marginsF_refl f _⟩
end

mutual
  theorem marginsT_symm (t : Tree L) {a b : I → TConfig A t}
      (h : MarginsT t a b) : MarginsT t b a := by
    cases t with
    | node l f => exact ⟨sameRows_symm h.1, marginsF_symm f h.2⟩
  theorem marginsF_symm (f : Forest L) {a b : I → FConfig A f}
      (h : MarginsF f a b) : MarginsF f b a := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_symm t h.1, marginsF_symm f h.2⟩
end

mutual
  theorem marginsT_trans (t : Tree L) {a b c : I → TConfig A t}
      (h₁ : MarginsT t a b) (h₂ : MarginsT t b c) : MarginsT t a c := by
    cases t with
    | node l f => exact ⟨sameRows_trans h₁.1 h₂.1, marginsF_trans f h₁.2 h₂.2⟩
  theorem marginsF_trans (f : Forest L) {a b c : I → FConfig A f}
      (h₁ : MarginsF f a b) (h₂ : MarginsF f b c) : MarginsF f a c := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_trans t h₁.1 h₂.1, marginsF_trans f h₁.2 h₂.2⟩
end

mutual
  theorem marginsT_reindex (t : Tree L) (a : I → TConfig A t) (σ : Equiv.Perm I) :
      MarginsT t a (fun i => a (σ i)) := by
    cases t with
    | node l f => exact ⟨sameRows_reindex _ σ, marginsF_reindex f _ σ⟩
  theorem marginsF_reindex (f : Forest L) (a : I → FConfig A f) (σ : Equiv.Perm I) :
      MarginsF f a (fun i => a (σ i)) := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_reindex t _ σ, marginsF_reindex f _ σ⟩
end

end Margins

section ColoredPermutations
variable {I : Type z} {C : Type w} [DecidableEq I]

theorem swap_preserves_color (c : I → C) {x y : I} (h : c x = c y) (i : I) :
    c (Equiv.swap x y i) = c i := by
  by_cases hx : i = x
  · subst i; simp [h]
  by_cases hy : i = y
  · subst i; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

def swapProduct (l : List (I × I)) : Equiv.Perm I :=
  (l.map (fun p => Equiv.swap p.1 p.2)).prod

/-- A colour-preserving permutation uses at most support-size minus one
colour-preserving transpositions. Identity and empty row sets are included. -/
theorem colored_factorization [Fintype I] (c : I → C) (σ : Equiv.Perm I)
    (hc : ∀ i, c (σ i) = c i) :
    ∃ l : List (I × I), swapProduct l = σ ∧
      (∀ p ∈ l, p.1 ≠ p.2 ∧ c p.1 = c p.2) ∧
      l.length ≤ σ.support.card - 1 := by
  classical
  by_cases hσ : σ = 1
  · subst σ
    exact ⟨[], by simp [swapProduct], by simp, by simp⟩
  have hm : ∃ x, σ x ≠ x := by
    by_contra h
    push_neg at h
    apply hσ
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hm
  let τ : Equiv.Perm I := Equiv.swap x (σ x) * σ
  have hxy : c x = c (σ x) := (hc x).symm
  have hτc : ∀ i, c (τ i) = c i := by
    intro i
    exact (swap_preserves_color c hxy (σ i)).trans (hc i)
  have hsmall : τ.support.card < σ.support.card :=
    Equiv.Perm.card_support_swap_mul hx
  obtain ⟨l, hprod, hcol, hlen⟩ := colored_factorization c τ hτc
  refine ⟨(x, σ x) :: l, ?_, ?_, ?_⟩
  · simp only [swapProduct, List.map_cons, List.prod_cons] at hprod ⊢
    rw [hprod]
    dsimp [τ]
    rw [← mul_assoc, Equiv.Perm.mul_def, Equiv.swap_swap, ← Equiv.Perm.one_def, one_mul]
  · intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst p; exact ⟨hx.symm, hxy⟩
    · exact hcol p h
  · have htwo : 2 ≤ σ.support.card := Equiv.Perm.two_le_card_support_of_ne_one hσ
    by_cases ht : τ = 1
    · have hz : τ.support.card = 0 := by simp [ht]
      simp only [List.length_cons]
      omega
    · have htTwo : 2 ≤ τ.support.card := Equiv.Perm.two_le_card_support_of_ne_one ht
      simp only [List.length_cons]
      omega
termination_by σ.support.card
decreasing_by exact hsmall

theorem colored_factorization_card [Fintype I] (c : I → C) (σ : Equiv.Perm I)
    (hc : ∀ i, c (σ i) = c i) :
    ∃ l : List (I × I), swapProduct l = σ ∧
      (∀ p ∈ l, p.1 ≠ p.2 ∧ c p.1 = c p.2) ∧
      l.length ≤ Fintype.card I - 1 := by
  obtain ⟨l, hl, hc', hlen⟩ := colored_factorization c σ hc
  refine ⟨l, hl, hc', hlen.trans ?_⟩
  exact Nat.sub_le_sub_right (Finset.card_le_univ _) 1

end ColoredPermutations

end CompatibleEdges
