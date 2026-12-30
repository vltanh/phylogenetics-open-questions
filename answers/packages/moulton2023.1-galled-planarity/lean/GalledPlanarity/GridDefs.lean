module

public import GalledPlanarity.Defs

@[expose] public noncomputable section

namespace GalledPlanarity

abbrev Span := ℝ × ℝ

def spaced (x y : ℝ) : Prop := x = y ∨ x + 4 ≤ y ∨ y + 4 ≤ x

def grid (E : Set Span) : Prop :=
  (∀ e ∈ E, e.1 + 4 ≤ e.2) ∧ ∀ e ∈ E, ∀ f ∈ E, spaced e.1 f.1 ∧ spaced e.2 f.2

def ordered (E : Set Span) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)

def grade (e : Span) : ℝ := 2 - 4 / (e.2 - e.1)

def middle (e : Span) : ℝ := (e.1 + e.2) / 2

def peak (e : Span) : ℝ := e.2 - e.1 - 2

def roof (e : Span) (x : ℝ) : ℝ := grade e * min (x - e.1) (e.2 - x)

def shadowed (E : Set Span) (e : Span) := ∃ c < e.1, (c, e.2) ∈ E

open Classical in
def tilt (E : Set Span) (e : Span) : ℝ := if shadowed E e then -1 else 1

def aboveBase (E : Set Span) (e : Span) (x y : ℝ) : Prop :=
  0 < y ∧ (y = roof e x ∨ ∃ t ∈ Set.Ioc (0 : ℝ) 1,
    x = middle e + tilt E e * t ∧ y = peak e + t)

def separated (E : Set Span) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ x y, aboveBase E e x y → ¬ aboveBase E f x y

def stalk (a delta x y : ℝ) : Prop :=
  0 < y ∧ y ≤ 1 ∧ x = a + delta * y

def donor (E : Set Span) (a delta : ℝ) : Prop :=
  -1 ≤ delta ∧ delta ≤ 1 ∧ ∀ e ∈ E, spaced a e.1 ∧ spaced a e.2 ∧
    (a = e.1 ∨ a = e.2 → delta = 0)

def spoke (a x y : ℝ) : Prop := -1 < y ∧ y ≤ 0 ∧ x = a * (y + 1)

def row (G : Graph) (p : ℕ → ℕ) : Prop :=
  Set.InjOn p (G.verts : Set ℕ) ∧ ∀ v ∈ G.verts, p v < G.verts.card

def place (p : ℕ → ℕ) (v : ℕ) : ℝ := 4 * (p v : ℝ)

def ends (p : ℕ → ℕ) (e : ℕ × ℕ) : Span :=
  (min (place p e.1) (place p e.2), max (place p e.1) (place p e.2))

def spans (G : Graph) (p : ℕ → ℕ) : Set Span := ends p '' (G.arcs : Set (ℕ × ℕ))

def tick (G : Graph) (v : ℕ) (d : ℝ) : Prop :=
  if ins G v ∪ outs G v = ∅ then d = -1 ∨ d = 1 else d = 0

def clearRow (G : Graph) (p : ℕ → ℕ) : Prop :=
  separated (spans G p) ∧
  (∀ v ∈ G.verts, ∀ d, tick G v d → ∀ e ∈ spans G p, ∀ x y,
    stalk (place p v) d x y → ¬ aboveBase (spans G p) e x y) ∧
  (∀ v ∈ G.verts, ∀ w ∈ G.verts, ∀ d r, tick G v d → tick G w r → ∀ x y,
    stalk (place p v) d x y → stalk (place p w) r x y → v = w ∧ d = r) ∧
  (∀ v ∈ G.verts, ∀ w ∈ G.verts, ∀ x y,
    spoke (place p v) x y → spoke (place p w) x y → v = w)

end GalledPlanarity
