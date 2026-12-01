import CompatibleEdges.Rows

universe u v w z
namespace CompatibleEdges

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [DecidableEq I] (cin : A → C)

mutual
  theorem reachT_margins {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) : MarginsT t a b := by
    cases h with
    | refl a => exact marginsT_refl _ _
    | swap a i j hc => exact marginsT_reindex _ _ (Equiv.swap i j)
    | below c h => exact ⟨sameRows_refl c, reachF_margins cin h⟩
    | trans h₁ h₂ => exact marginsT_trans _ (reachT_margins cin h₁) (reachT_margins cin h₂)
  theorem reachF_margins {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) : MarginsF f a b := by
    cases h with
    | nil a b => trivial
    | cons h₁ h₂ => exact ⟨reachT_margins cin h₁, reachF_margins cin h₂⟩
end

mutual
  theorem reachT_boundary {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) : ∀ i, cin (root (a i)) = cin (root (b i)) := by
    cases h with
    | refl a => intro i; rfl
    | swap a i j hc =>
      intro r
      exact (swap_preserves_color (fun s => cin (root (a s))) hc r).symm
    | below c h => intro i; rfl
    | trans h₁ h₂ =>
      intro i
      exact (reachT_boundary cin h₁ i).trans (reachT_boundary cin h₂ i)
  theorem reachF_boundary {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) : ∀ i, colors cin f (a i) = colors cin f (b i) := by
    cases h with
    | nil a b => intro i; rfl
    | cons h₁ h₂ =>
      intro i
      exact congrArg₂ List.cons (reachT_boundary cin h₁ i) (reachF_boundary cin h₂ i)
end

variable (cout : A → List C) (allowed : L → A → Prop)

mutual
  theorem reachT_valid {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) (ha : ∀ i, ValidT cin cout allowed t (a i)) :
      ∀ i, ValidT cin cout allowed t (b i) := by
    cases h with
    | refl a => exact ha
    | swap a i j hc => exact fun r => ha (Equiv.swap i j r)
    | below c h =>
      intro i
      exact ⟨(ha i).1,
        reachF_valid cin cout allowed h (fun j => (ha j).2.1) i,
        (reachF_boundary cin h i).symm.trans (ha i).2.2⟩
    | trans h₁ h₂ =>
      exact reachT_valid cin cout allowed h₂ (reachT_valid cin cout allowed h₁ ha)
  theorem reachF_valid {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) (ha : ∀ i, ValidF cin cout allowed f (a i)) :
      ∀ i, ValidF cin cout allowed f (b i) := by
    cases h with
    | nil a b => exact fun _ => True.intro
    | cons h₁ h₂ =>
      exact fun i => ⟨reachT_valid cin cout allowed h₁ (fun j => (ha j).1) i,
        reachF_valid cin cout allowed h₂ (fun j => (ha j).2) i⟩
end

theorem realize_swaps {t : Tree L} (a : I → TConfig A t) (l : List (I × I))
    (hc : ∀ p ∈ l, cin (root (a p.1)) = cin (root (a p.2))) :
    TReach cin t a (fun i => a (swapProduct l i)) l.length := by
  induction l generalizing a with
  | nil => simpa [swapProduct] using TReach.refl (cin := cin) a
  | cons p l ih =>
    have hp := hc p (by simp)
    let b : I → TConfig A t := fun i => a (Equiv.swap p.1 p.2 i)
    have hcol : ∀ i, cin (root (b i)) = cin (root (a i)) :=
      swap_preserves_color (fun i => cin (root (a i))) hp
    have hl : ∀ q ∈ l, cin (root (b q.1)) = cin (root (b q.2)) := by
      intro q hq
      exact (hcol q.1).trans ((hc q (by simp [hq])).trans (hcol q.2).symm)
    have h := TReach.trans (TReach.swap (cin := cin) a p.1 p.2 hp) (ih b hl)
    simpa [b, swapProduct, Equiv.Perm.mul_apply, Nat.add_comm] using h

theorem realize_permutation [Fintype I] {t : Tree L} (a : I → TConfig A t)
    (σ : Equiv.Perm I) (hc : ∀ i, cin (root (a (σ i))) = cin (root (a i))) :
    ∃ k ≤ Fintype.card I - 1, TReach cin t a (fun i => a (σ i)) k := by
  obtain ⟨l, hl, hcol, hlen⟩ := colored_factorization_card
    (fun i => cin (root (a i))) σ hc
  refine ⟨l.length, hlen, ?_⟩
  simpa only [hl] using realize_swaps cin a l (fun p hp => (hcol p hp).2)

end CompatibleEdges
