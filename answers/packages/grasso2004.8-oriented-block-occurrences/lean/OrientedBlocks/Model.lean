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
