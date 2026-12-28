import CompatibleEdges.Rows

universe u v w z
namespace CompatibleEdges

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [DecidableEq I] (cin : A → C)

mutual
  theorem reachT_margins {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) : MarginsT t a b := by
    refine TReach.rec
      (motive_1 := fun t a b _ _ => MarginsT t a b)
      (motive_2 := fun f a b _ _ => MarginsF f a b)
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a
      exact marginsT_refl _ _
    · intro t a i j hc
      exact marginsT_reindex _ _ (Equiv.swap i j)
    · intro l f c a b k h ih
      exact ⟨sameRows_refl c, ih⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂
      exact marginsT_trans _ ih₁ ih₂
    · intro a b
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂
      exact ⟨ih₁, ih₂⟩
  theorem reachF_margins {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) : MarginsF f a b := by
    refine FReach.rec
      (motive_1 := fun t a b _ _ => MarginsT t a b)
      (motive_2 := fun f a b _ _ => MarginsF f a b)
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a
      exact marginsT_refl _ _
    · intro t a i j hc
      exact marginsT_reindex _ _ (Equiv.swap i j)
    · intro l f c a b k h ih
      exact ⟨sameRows_refl c, ih⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂
      exact marginsT_trans _ ih₁ ih₂
    · intro a b
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂
      exact ⟨ih₁, ih₂⟩
end

mutual
  theorem reachT_boundary {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) : ∀ i, cin (root (a i)) = cin (root (b i)) := by
    refine TReach.rec
      (motive_1 := fun t a b _ _ => ∀ i, cin (root (a i)) = cin (root (b i)))
      (motive_2 := fun f a b _ _ => ∀ i, colors cin f (a i) = colors cin f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a i
      rfl
    · intro t a i j hc r
      exact (swap_preserves_color (fun s => cin (root (a s))) hc r).symm
    · intro l f c a b k h ih i
      rfl
    · intro t a b c k m h₁ h₂ ih₁ ih₂ i
      exact (ih₁ i).trans (ih₂ i)
    · intro a b i
      rfl
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ i
      exact congrArg₂ List.cons (ih₁ i) (ih₂ i)
  theorem reachF_boundary {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) : ∀ i, colors cin f (a i) = colors cin f (b i) := by
    refine FReach.rec
      (motive_1 := fun t a b _ _ => ∀ i, cin (root (a i)) = cin (root (b i)))
      (motive_2 := fun f a b _ _ => ∀ i, colors cin f (a i) = colors cin f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a i
      rfl
    · intro t a i j hc r
      exact (swap_preserves_color (fun s => cin (root (a s))) hc r).symm
    · intro l f c a b k h ih i
      rfl
    · intro t a b c k m h₁ h₂ ih₁ ih₂ i
      exact (ih₁ i).trans (ih₂ i)
    · intro a b i
      rfl
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ i
      exact congrArg₂ List.cons (ih₁ i) (ih₂ i)
end

variable (cout : A → List C) (allowed : L → A → Prop)

mutual
  theorem reachT_valid {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) (ha : ∀ i, ValidT cin cout allowed t (a i)) :
      ∀ i, ValidT cin cout allowed t (b i) := by
    refine TReach.rec
      (motive_1 := fun t a b _ _ => (∀ i, ValidT cin cout allowed t (a i)) → ∀ i, ValidT cin cout allowed t (b i))
      (motive_2 := fun f a b _ _ => (∀ i, ValidF cin cout allowed f (a i)) → ∀ i, ValidF cin cout allowed f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h ha
    · intro t a ha
      exact ha
    · intro t a i j hc ha r
      exact ha (Equiv.swap i j r)
    · intro l f c a b k h ih ha i
      exact ⟨(ha i).1, ih (fun j => (ha j).2.1) i,
        (reachF_boundary cin h i).symm.trans (ha i).2.2⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂ ha
      exact ih₂ (ih₁ ha)
    · intro a b ha i
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ ha i
      exact ⟨ih₁ (fun j => (ha j).1) i, ih₂ (fun j => (ha j).2) i⟩
  theorem reachF_valid {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) (ha : ∀ i, ValidF cin cout allowed f (a i)) :
      ∀ i, ValidF cin cout allowed f (b i) := by
    refine FReach.rec
      (motive_1 := fun t a b _ _ => (∀ i, ValidT cin cout allowed t (a i)) → ∀ i, ValidT cin cout allowed t (b i))
      (motive_2 := fun f a b _ _ => (∀ i, ValidF cin cout allowed f (a i)) → ∀ i, ValidF cin cout allowed f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h ha
    · intro t a ha
      exact ha
    · intro t a i j hc ha r
      exact ha (Equiv.swap i j r)
    · intro l f c a b k h ih ha i
      exact ⟨(ha i).1, ih (fun j => (ha j).2.1) i,
        (reachF_boundary cin h i).symm.trans (ha i).2.2⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂ ha
      exact ih₂ (ih₁ ha)
    · intro a b ha i
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ ha i
      exact ⟨ih₁ (fun j => (ha j).1) i, ih₂ (fun j => (ha j).2) i⟩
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
