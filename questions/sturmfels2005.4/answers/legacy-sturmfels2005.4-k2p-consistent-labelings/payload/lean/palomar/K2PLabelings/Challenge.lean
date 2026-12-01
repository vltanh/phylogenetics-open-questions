import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace K2PLabelings

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq, Repr

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

inductive Label where
  | z
  | o
  | s
  deriving DecidableEq, Fintype, Repr

abbrev State := Bool × Bool

def addState (g h : State) : State := (Bool.xor g.1 h.1, Bool.xor g.2 h.2)

def label : State → Label
  | (false, false) => .z
  | (false, true) => .o
  | (true, _) => .s

def representative : Label → State
  | .z => (false, false)
  | .o => (false, true)
  | .s => (true, false)

def allowedPairs : Label → Finset (Label × Label)
  | .z => {(.z, .z), (.o, .o), (.s, .s)}
  | .o => {(.z, .o), (.o, .z), (.s, .s)}
  | .s => {(.z, .s), (.o, .s), (.s, .z), (.s, .o)}

def Compatible (a b c : Label) : Prop := (b, c) ∈ allowedPairs a

instance (a b c : Label) : Decidable (Compatible a b c) :=
  inferInstanceAs (Decidable ((b, c) ∈ allowedPairs a))

def Raw : Tree → Type
  | .leaf => Label
  | .fork l r => Label × Raw l × Raw r

instance rawFintype : (t : Tree) → Fintype (Raw t)
  | .leaf => inferInstanceAs (Fintype Label)
  | .fork l r => by
      letI := rawFintype l
      letI := rawFintype r
      exact inferInstanceAs (Fintype (Label × Raw l × Raw r))

instance rawDecidableEq : (t : Tree) → DecidableEq (Raw t)
  | .leaf => inferInstanceAs (DecidableEq Label)
  | .fork l r => by
      letI := rawDecidableEq l
      letI := rawDecidableEq r
      exact inferInstanceAs (DecidableEq (Label × Raw l × Raw r))

def top : (t : Tree) → Raw t → Label
  | .leaf, x => x
  | .fork _ _, x => x.1

def Local : (t : Tree) → Raw t → Prop
  | .leaf, _ => True
  | .fork l r, x =>
      Compatible x.1 (top l x.2.1) (top r x.2.2) ∧
        Local l x.2.1 ∧ Local r x.2.2

instance localDecidable : (t : Tree) → (x : Raw t) → Decidable (Local t x)
  | .leaf, _ => inferInstanceAs (Decidable True)
  | .fork l r, x => by
      letI := localDecidable l x.2.1
      letI := localDecidable r x.2.2
      exact inferInstanceAs (Decidable
        (Compatible x.1 (top l x.2.1) (top r x.2.2) ∧
          Local l x.2.1 ∧ Local r x.2.2))

def LeafInput : Tree → Type
  | .leaf => State
  | .fork l r => LeafInput l × LeafInput r

instance inputFintype : (t : Tree) → Fintype (LeafInput t)
  | .leaf => inferInstanceAs (Fintype State)
  | .fork l r => by
      letI := inputFintype l
      letI := inputFintype r
      exact inferInstanceAs (Fintype (LeafInput l × LeafInput r))

instance inputDecidableEq : (t : Tree) → DecidableEq (LeafInput t)
  | .leaf => inferInstanceAs (DecidableEq State)
  | .fork l r => by
      letI := inputDecidableEq l
      letI := inputDecidableEq r
      exact inferInstanceAs (DecidableEq (LeafInput l × LeafInput r))

def total : (t : Tree) → LeafInput t → State
  | .leaf, u => u
  | .fork l r, u => addState (total l u.1) (total r u.2)

def induced : (t : Tree) → LeafInput t → Raw t
  | .leaf, u => label u
  | .fork l r, u =>
      (label (addState (total l u.1) (total r u.2)), induced l u.1, induced r u.2)

abbrev FixedFibre (t : Tree) (x : Raw t) (g : State) :=
  {u : LeafInput t // total t u = g ∧ induced t u = x}

noncomputable instance fixedFibreFintype (t : Tree) (x : Raw t) (g : State) :
    Fintype (FixedFibre t x g) := by
  classical
  exact inferInstance

noncomputable def imageSize (t : Tree) : ℕ := by
  classical
  exact Fintype.card (Set.range (induced t))

noncomputable def fibreSize (t : Tree) (x : Raw t) : ℕ := by
  classical
  exact Fintype.card {u : LeafInput t // induced t u = x}

def starFlag (a : Label) : ℕ := if a = .s then 1 else 0

def joinFlag (a b : Label) : ℕ := if a = .s ∧ b = .s then 1 else 0

def joins : (t : Tree) → Raw t → ℕ
  | .leaf, _ => 0
  | .fork l r, x =>
      joins l x.2.1 + joins r x.2.2 + joinFlag (top l x.2.1) (top r x.2.2)

def leafStars : (t : Tree) → Raw t → ℕ
  | .leaf, x => starFlag x
  | .fork l r, x => leafStars l x.2.1 + leafStars r x.2.2

def pairMul (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def transfer : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => pairMul (transfer n) (2, 1)

/-- `number n` is the proposed count for an unrooted tree on `n` leaves.
Only `n ≥ 1` is used; the natural subtraction fixes an immaterial value at 0. -/
def number (n : ℕ) : ℕ := (transfer (n - 1)).1 + (transfer (n - 1)).2

end K2PLabelings
-- END SHARED DEFINITIONS

open K2PLabelings

namespace K2PLabelingsChallenge

theorem local_iff_image (t : Tree) (x : Raw t) :
    Local t x ↔ ∃ u : LeafInput t, induced t u = x := by
  sorry

theorem realization_at_total (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    ∃ u : LeafInput t, total t u = g ∧ induced t u = x := by
  sorry

theorem input_card (t : Tree) : Fintype.card (LeafInput t) = 4 ^ t.leaves := by
  sorry

theorem image_size_transfer (t : Tree) :
    imageSize t = (transfer t.leaves).1 + (transfer t.leaves).2 := by
  sorry

theorem image_size_number (t : Tree) : imageSize t = number (t.leaves + 1) := by
  sorry

theorem shape_independent (t u : Tree) (h : t.leaves = u.leaves) :
    imageSize t = imageSize u := by
  sorry

theorem number_initial : number 1 = 1 ∧ number 2 = 3 := by
  sorry

theorem number_recurrence (n : ℕ) :
    number (n + 3) + 2 * number (n + 1) = 4 * number (n + 2) := by
  sorry

theorem image_size_closed (t : Tree) :
    4 * (imageSize t : ℝ) =
      (2 + Real.sqrt 2) ^ (t.leaves + 1) +
      (2 - Real.sqrt 2) ^ (t.leaves + 1) := by
  sorry

theorem fixed_fibre_count (t : Tree) (x : Raw t) (g : State)
    (hx : Local t x) (hg : label g = top t x) :
    Fintype.card (FixedFibre t x g) = 2 ^ joins t x := by
  sorry

theorem fibre_size (t : Tree) (x : Raw t) (hx : Local t x) :
    fibreSize t x = 2 ^ (joins t x + starFlag (top t x)) := by
  sorry

theorem leaf_stars_balance (t : Tree) (x : Raw t) (hx : Local t x) :
    leafStars t x = 2 * joins t x + starFlag (top t x) := by
  sorry

theorem fibre_endpoint_exponent (t : Tree) (x : Raw t) (hx : Local t x) :
    2 * (joins t x + starFlag (top t x)) =
      leafStars t x + starFlag (top t x) := by
  sorry

end K2PLabelingsChallenge
