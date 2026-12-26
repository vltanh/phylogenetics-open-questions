module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace OrientedBlocks

variable {E W A : Type*}

abbrev Quality := ℤ × ℤ

def betterOrEqual (p q : Quality) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

structure Segmentation (E : Type*) where
  source : E → ℕ
  target : E → ℕ
  weight : E → Quality

def Segmentation.Forward (G : Segmentation E) (n : ℕ) : Prop :=
  ∀ e, G.source e < G.target e ∧ G.target e ≤ n

def IsRoute (G : Segmentation E) : ℕ → ℕ → List E → Prop
  | a, b, [] => a = b
  | a, b, e :: rest => G.source e = a ∧ IsRoute G (G.target e) b rest

def quality (G : Segmentation E) (route : List E) : Quality :=
  ((route.map fun e => (G.weight e).1).sum, (route.map fun e => (G.weight e).2).sum)

noncomputable def routes [Fintype E] [DecidableEq E]
    (G : Segmentation E) (limit a b : ℕ) : Finset (List E) := by
  classical
  let raw := (Finset.range (limit + 1)).biUnion (fun k =>
    (Finset.univ : Finset (Fin k → E)).image List.ofFn)
  exact raw.filter (IsRoute G a b)

noncomputable def optimal [Fintype E] [DecidableEq E]
    (G : Segmentation E) (limit a b : ℕ) : Finset (List E) := by
  classical
  let paths := routes G limit a b
  exact paths.filter fun p => ∀ q ∈ paths, betterOrEqual (quality G q) (quality G p)

def expand (dictionary : W → List A) : List (W ⊕ A) → List A :=
  List.flatMap (fun unit => unit.elim dictionary fun symbol => [symbol])

def AllowedLiteral (inDictionary : A → Prop) : W ⊕ A → Prop
  | Sum.inl _ => True
  | Sum.inr symbol => ¬ inDictionary symbol

end OrientedBlocks
-- END SHARED DEFINITIONS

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
