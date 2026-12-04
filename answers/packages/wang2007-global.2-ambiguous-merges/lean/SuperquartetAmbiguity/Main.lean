import Mathlib

/-! Draft statements for positive boxes and joint super-quartet branching. -/

noncomputable section

namespace SuperquartetAmbiguity

abbrev Row := Fin 3 → ℝ

structure Box where
  lower : Row
  upper : Row
  positive : ∀ i, 0 < lower i
  ordered : ∀ i, lower i ≤ upper i

def InBox (b : Box) (L : Row) : Prop :=
  ∀ i, b.lower i ≤ L i ∧ L i ≤ b.upper i

def normalize (L : Row) : Row := fun i => L i / (∑ j, L j)

def Simplex (p : Row) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def RowPoly (b : Box) (p : Row) : Prop :=
  Simplex p ∧ ∀ i j, b.lower i * p j ≤ b.upper j * p i

def LiftedPoly (b : Box) (p : Row) : Prop :=
  Simplex p ∧ ∃ s : ℝ, 0 ≤ s ∧
    ∀ i, b.lower i * s ≤ p i ∧ p i ≤ b.upper i * s

def Corner (b : Box) (L : Row) : Prop :=
  ∀ i, L i = b.lower i ∨ L i = b.upper i

def weighted (c L : Row) : ℝ := ∑ i, c i * normalize L i

theorem normalized_box_iff (b : Box) (p : Row) :
    RowPoly b p ↔ ∃ L : Row, InBox b L ∧ normalize L = p := by
  sorry

theorem normalization_scale_iff (b : Box) (p : Row) :
    RowPoly b p ↔ LiftedPoly b p := by
  sorry

theorem corner_extrema (b : Box) (c : Row) :
    ∃ lo hi : Row, Corner b lo ∧ Corner b hi ∧
      ∀ L : Row, InBox b L → weighted c lo ≤ weighted c L ∧ weighted c L ≤ weighted c hi := by
  sorry

variable {Q E : Type*} [DecidableEq Q] [LinearOrder E]

/-- A row of the score matrix is represented by its resolution indicators.
    In a legal state, each pair receives one indicator per containing quartet. -/
structure Stage (Q E : Type*) where
  keys : Finset Q
  candidates : Finset E
  coefficient : E → Q → Row
  chosen : E

def score (s : Stage Q E) (p : Q → Row) (e : E) : ℝ :=
  ∑ q ∈ s.keys, ∑ i, s.coefficient e q i * p q i

def IsWinner (s : Stage Q E) (p : Q → Row) : Prop :=
  s.chosen ∈ s.candidates ∧
    ∀ e ∈ s.candidates, e ≠ s.chosen →
      if e < s.chosen then score s p e < score s p s.chosen
      else score s p e ≤ score s p s.chosen

def Program (boxes : Q → Box) (keys : Finset Q) (history : List (Stage Q E)) : Prop :=
  ∃ p : Q → Row, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ q ∈ keys, RowPoly (boxes q) (p q)) ∧
    ∀ s ∈ history, s.chosen ∈ s.candidates ∧
      ∀ e ∈ s.candidates, e ≠ s.chosen →
        (if e < s.chosen then δ else 0) ≤ score s p s.chosen - score s p e

def Realized (boxes : Q → Box) (history : List (Stage Q E)) : Prop :=
  ∃ L : Q → Row, (∀ q, InBox (boxes q) (L q)) ∧
    ∀ s ∈ history, IsWinner s (fun q => normalize (L q))

theorem aggregate_corner_extrema (boxes : Q → Box) (s : Stage Q E) (a b : E) :
    ∃ lo hi : Q → Row,
      (∀ q, Corner (boxes q) (lo q) ∧ Corner (boxes q) (hi q)) ∧
      ∀ L : Q → Row, (∀ q, InBox (boxes q) (L q)) →
        score s (fun q => normalize (lo q)) a - score s (fun q => normalize (lo q)) b ≤
          score s (fun q => normalize (L q)) a - score s (fun q => normalize (L q)) b ∧
        score s (fun q => normalize (L q)) a - score s (fun q => normalize (L q)) b ≤
          score s (fun q => normalize (hi q)) a - score s (fun q => normalize (hi q)) b := by
  sorry

theorem prefix_program_iff (boxes : Q → Box) (keys : Finset Q)
    (history : List (Stage Q E)) (keysCover : ∀ s ∈ history, s.keys ⊆ keys) :
    Program boxes keys history ↔ Realized boxes history := by
  sorry

/-- The modeled completed histories obey the component merge rules.
    The topology map sends each completed history to its unrooted split set. -/
theorem output_set_exact {T : Type*} (boxes : Q → Box)
    (histories : Set (List (Stage Q E))) (topology : List (Stage Q E) → T)
    (keys : List (Stage Q E) → Finset Q)
    (keysCover : ∀ history ∈ histories, ∀ s ∈ history, s.keys ⊆ keys history) :
    {t | ∃ h ∈ histories, topology h = t ∧ Program boxes (keys h) h} =
      {t | ∃ h ∈ histories, topology h = t ∧ Realized boxes h} := by
  sorry

/-- Score comparison for the target-tree construction. Every cherry displays
    the selected split throughout its support. A noncherry has at least one
    discordant quartet despite having the same number of contributions. -/
theorem target_cherry_strict (H : ℝ) (height : 1 < H)
    (cherry other : Finset Q) (nEqual : cherry.card = other.card)
    (displays : Q → Prop) [DecidablePred displays]
    (discordant : ∃ q ∈ other, ¬ displays q) :
    (∑ q ∈ other, if displays q then H / (H+2) else 1 / (H+2)) <
      (∑ _q ∈ cherry, H / (H+2)) := by
  sorry

/-- The two blocking comparisons obtained from the fixed six-leaf rows.
    The exact Python checker evaluates the two numerical coefficients from
    the raw table and checks the remaining rivals and endpoint conventions. -/
theorem shared_row_excludes_prefix (x : ℝ)
    (first : 0 ≤ (4247 : ℝ)/9360 - x)
    (second : 0 < x - (97 : ℝ)/180) : False := by
  sorry

end SuperquartetAmbiguity
