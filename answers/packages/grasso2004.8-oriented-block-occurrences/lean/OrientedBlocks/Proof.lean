module

public import OrientedBlocks.Model

@[expose] public section

namespace OrientedBlocksChallenge

open OrientedBlocks

variable {E W A : Type*}

theorem opposite_order_impossible {C : Type*} [PartialOrder C] (a b : C)
    (one : a < b) (two : b < a) : False := by
  sorry

theorem route_length (G : Segmentation E) (n : ℕ) (hG : G.Forward n)
    (a b : ℕ) (p : List E) (hp : IsRoute G a b p) :
    p.length ≤ b - a := by
  sorry

theorem occurrence_count [Fintype E] [DecidableEq E] (G : Segmentation E) (n : ℕ)
    (hG : G.Forward n) (edge : E) (left right whole : List E)
    (hl : left ∈ optimal G n 0 (G.source edge))
    (hr : right ∈ optimal G n (G.target edge) n)
    (hw : whole ∈ optimal G n 0 n) :
    ((optimal G n 0 n).filter (edge ∈ ·)).card =
      if quality G left + G.weight edge + quality G right = quality G whole then
        (optimal G n 0 (G.source edge)).card * (optimal G n (G.target edge) n).card
      else 0 := by
  sorry

theorem prefix_free_decoder (dictionary : W → List A) (inDictionary : A → Prop)
    (nonempty : ∀ w, dictionary w ≠ [])
    (inside : ∀ w a, a ∈ dictionary w → inDictionary a)
    (prefixFree : ∀ w u, List.IsPrefix (dictionary w) (dictionary u) → w = u)
    (x y : List (W ⊕ A))
    (hx : ∀ token ∈ x, AllowedLiteral inDictionary token)
    (hy : ∀ token ∈ y, AllowedLiteral inDictionary token)
    (h : expand dictionary x = expand dictionary y) : x = y := by
  sorry

end OrientedBlocksChallenge
