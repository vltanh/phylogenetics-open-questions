import GalledMinors.Minors

namespace GalledMinors

open Vertex

abbrev VertexCode (n : ℕ) :=
  Fin (slots n) ⊕ Incidence n ⊕ Incidence n ⊕ Pair n ⊕ Pair n ⊕ Unit

def vertexEquiv (n : ℕ) : Vertex n ≃ VertexCode n where
  toFun
    | .spine k => .inl k
    | .port p => .inr (.inl p)
    | .bud p => .inr (.inr (.inl p))
    | .hybrid h => .inr (.inr (.inr (.inl h)))
    | .tip h => .inr (.inr (.inr (.inr (.inl h))))
    | .tail => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl k => .spine k
    | .inr (.inl p) => .port p
    | .inr (.inr (.inl p)) => .bud p
    | .inr (.inr (.inr (.inl h))) => .hybrid h
    | .inr (.inr (.inr (.inr (.inl h)))) => .tip h
    | .inr (.inr (.inr (.inr (.inr _)))) => .tail
  left_inv v := by cases v <;> rfl
  right_inv c := by rcases c with k | p | p | h | h | ⟨⟩ <;> rfl

instance {n : ℕ} : DecidablePred (Leaf (@Arc n)) := by
  intro v
  unfold Leaf
  infer_instance

instance {n : ℕ} : DecidablePred (Hybrid (@Arc n)) := by
  intro v
  unfold Hybrid Two
  infer_instance

noncomputable def hybridEquiv (n : ℕ) : Pair n ≃ {v : Vertex n // Hybrid Arc v} :=
  Equiv.ofBijective (fun h => ⟨.hybrid h, is_hybrid h⟩) (by
    constructor
    · intro a b he
      exact Vertex.hybrid.inj (congrArg Subtype.val he)
    · rintro ⟨v, hv⟩
      obtain ⟨h, rfl⟩ := (hybrid_iff v).mp hv
      exact ⟨h, rfl⟩)

abbrev LeafCode (n : ℕ) := Incidence n ⊕ Pair n ⊕ Unit

def leafOfCode {n : ℕ} : LeafCode n → {v : Vertex n // Leaf Arc v}
  | .inl p => ⟨.bud p, bud_leaf p⟩
  | .inr (.inl h) => ⟨.tip h, tip_leaf h⟩
  | .inr (.inr _) => ⟨.tail, tail_leaf⟩

noncomputable def leafEquiv (n : ℕ) : LeafCode n ≃ {v : Vertex n // Leaf Arc v} :=
  Equiv.ofBijective leafOfCode (by
    constructor
    · intro a b he
      have hv := congrArg Subtype.val he
      rcases a with a | a | ⟨⟩ <;> rcases b with b | b | ⟨⟩ <;>
        simp_all [leafOfCode]
    · rintro ⟨v, hv⟩
      cases v with
      | spine k => exact False.elim (hv (.port ((serial n).symm k)) (by simp))
      | port p => exact False.elim (hv (.bud p) (by simp))
      | hybrid h => exact False.elim (hv (.tip h) (by simp))
      | bud p => exact ⟨.inl p, rfl⟩
      | tip h => exact ⟨.inr (.inl h), rfl⟩
      | tail => exact ⟨.inr (.inr ()), rfl⟩)

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 8 * n ^ 2 + 1 := by
  calc
    Fintype.card (Vertex n) = Fintype.card (VertexCode n) :=
      Fintype.card_congr (vertexEquiv n)
    _ = 8 * n ^ 2 + 1 := by
      simp only [VertexCode, Incidence, Pair, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_unit, pow_two]
      unfold slots
      simp only [← Nat.mul_assoc n n 2]
      omega

theorem hybrid_count (n : ℕ) :
    Fintype.card {v : Vertex n // Hybrid Arc v} = n ^ 2 := by
  calc
    Fintype.card {v : Vertex n // Hybrid Arc v} = Fintype.card (Pair n) :=
      (Fintype.card_congr (hybridEquiv n)).symm
    _ = n ^ 2 := by simp [Pair, pow_two]

theorem leaf_count (n : ℕ) :
    Fintype.card {v : Vertex n // Leaf Arc v} = 3 * n ^ 2 + 1 := by
  calc
    Fintype.card {v : Vertex n // Leaf Arc v} = Fintype.card (LeafCode n) :=
      (Fintype.card_congr (leafEquiv n)).symm
    _ = 3 * n ^ 2 + 1 := by
      simp only [LeafCode, Incidence, Pair, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_unit, pow_two]
      simp only [← Nat.mul_assoc n n 2]
      omega

end GalledMinors
