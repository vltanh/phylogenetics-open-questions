module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ThinBinets

abbrev Word (ι : Type) := ι → Fin 3

noncomputable instance wordFintype (ι : Type) [Fintype ι] : Fintype (Word ι) := by
  classical
  exact Pi.instFintype

noncomputable def agreement {ι : Type} [Fintype ι] (x y : Word ι) : ℕ := by
  classical
  exact ∑ i, if x i = y i then 1 else 0

noncomputable def potential {ι : Type} [Fintype ι] (a : ℝ) (x y : Word ι) : ℝ := by
  classical
  exact ∏ i, if x i = y i then a else 1

/-- A binary expression for a triangle-only level-1 profile. False is parallel
composition (tree type across children); true is ordered series composition. -/
inductive Expr (n : ℕ) where
  | leaf (label : Fin n)
  | join (series : Bool) (left right : Expr n)
  deriving DecidableEq, Repr

def Expr.leafCount {n : ℕ} : Expr n → ℕ
  | .leaf _ => 1
  | .join _ l r => l.leafCount + r.leafCount

def Expr.labels {n : ℕ} : Expr n → Finset (Fin n)
  | .leaf a => {a}
  | .join _ l r => l.labels ∪ r.labels

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- 0 is T(x,y), 1 is R(x;y), and 2 is R(y;x), with x < y.
The definition is total on expressions with repeated or missing labels;
phylogenetic expressions use each label exactly once. -/
def Expr.colour {n : ℕ} : Expr n → Fin n → Fin n → Fin 3
  | .leaf _, _, _ => 0
  | .join s l r, x, y =>
      if x ∈ l.labels then
        if y ∈ l.labels then l.colour x y else if s then 1 else 0
      else if y ∈ l.labels then (if s then 2 else 0)
      else r.colour x y

def Expr.profile {n : ℕ} (t : Expr n) : Word (Pair n) :=
  fun p => t.colour p.val.1 p.val.2

abbrev Token (n : ℕ) := Fin n ⊕ Bool

def Expr.encode {n : ℕ} : Expr n → List (Token n)
  | .leaf a => [.inl a]
  | .join s l r => .inr s :: (l.encode ++ r.encode)

/-- Prefix decoding by a stack, read from right to left. Malformed words
have a harmless total interpretation; only encoded expressions are used. -/
def readStack {n : ℕ} : List (Token n) → List (Expr n)
  | [] => []
  | .inl a :: xs => .leaf a :: readStack xs
  | .inr s :: xs =>
      match readStack xs with
      | l :: r :: rest => .join s l r :: rest
      | _ => []

abbrev Code (n : ℕ) := List.Vector (Token n) (2 * n - 1)

def decodeProfile {n : ℕ} (c : Code n) : Word (Pair n) :=
  match readStack c.val with
  | t :: _ => t.profile
  | [] => fun _ => 0

/-- The positive exponential-moment margin obtained by choosing `a = 1 + ε`.
No concentration inequality or entropy hypothesis is assumed. -/
noncomputable def momentGap (ε : ℝ) : ℝ :=
  (1 / 3 + ε) * Real.log (1 + ε) - Real.log ((3 + ε) / 3)

end ThinBinets
-- END SHARED DEFINITIONS

namespace ThinBinetsChallenge

open ThinBinets Filter Topology

theorem moment_identity {ι : Type} [Fintype ι] (a : ℝ) (y : Word ι) :
    (∑ x : Word ι, a ^ agreement x y) = (a + 2) ^ Fintype.card ι := by
  sorry

theorem bad_count_bound {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ) :
    ((Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))).card : ℝ) *
      a ^ k ≤ (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
  sorry

theorem finite_obstruction {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ)
    (h : (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι <
      3 ^ Fintype.card ι * a ^ k) :
    ∃ x : Word ι, ∀ c, agreement x (f c) < k := by
  sorry

theorem read_encode {n : ℕ} (t : Expr n) (rest : List (Token n)) :
    readStack (t.encode ++ rest) = t :: readStack rest := by
  sorry

theorem encode_length {n : ℕ} (t : Expr n) :
    t.encode.length + 1 = 2 * t.leafCount := by
  sorry

theorem expression_is_encoded {n : ℕ} (t : Expr n) (ht : t.leafCount = n) :
    ∃ c : Code n, decodeProfile c = t.profile := by
  sorry

theorem code_card (n : ℕ) :
    Fintype.card (Code n) = (n + 2) ^ (2 * n - 1) := by
  sorry

theorem binet_obstruction (n k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h : (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
      (a + 2) ^ Fintype.card (Pair n) <
      3 ^ Fintype.card (Pair n) * a ^ k) :
    ∃ x : Word (Pair n), ∀ t : Expr n, t.leafCount = n →
      agreement x t.profile < k := by
  sorry

theorem momentGap_pos {ε : ℝ} (hε : 0 < ε) : 0 < momentGap ε := by
  sorry

theorem prefix_entropy_eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
        δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  sorry

theorem power_certificate_of_entropy (n N k : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hk : ((1 / 3 : ℝ) + ε) * (N : ℝ) ≤ k)
    (he : (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
      (N : ℝ) * momentGap ε) :
    (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) * (3 + ε) ^ N <
      3 ^ N * (1 + ε) ^ k := by
  sorry

theorem asymptotic_third_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Word (Pair n),
      ∀ t : Expr n, t.leafCount = n →
        (agreement x t.profile : ℝ) <
          ((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ) := by
  sorry

end ThinBinetsChallenge
