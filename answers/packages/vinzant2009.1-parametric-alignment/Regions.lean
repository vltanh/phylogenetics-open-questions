import Alignment

/-! Strict region separation and the integral change of coordinates.
These arithmetic statements use the same actual block words as the WLCS theorem. -/
namespace ParametricAlignment
open List

def chooseBases (w : α → Nat) (s : Nat) (g : Block α) : Bool :=
  decide (g.copies * s ≤ mass (weight w s) (leftPart g))

def blockScore (w : α → Nat) (s : Nat) (b : Bool) (g : Block α) :=
  if b then mass (weight w s) (leftPart g) else g.copies * s

def selected (w : α → Nat) (s : Nat) (choice : Block α → Bool) : List (Block α) → Nat
  | [] => 0
  | g :: gs => blockScore w s (choice g) g + selected w s choice gs

private theorem winner (w : α → Nat) (s : Nat) (g : Block α) :
    blockScore w s (chooseBases w s g) g = best w s g := by
  by_cases h : g.copies * s ≤ mass (weight w s) (leftPart g)
  · simp [chooseBases, blockScore, best, h, Nat.max_eq_left h]
  · simp [chooseBases, blockScore, best, h, Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem chosen_total (w : α → Nat) (s : Nat) (gs : List (Block α)) :
    selected w s (chooseBases w s) gs = total w s gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [selected, total, winner, ih]

private theorem block_le (w : α → Nat) (s : Nat) (g : Block α) (b : Bool) :
    blockScore w s b g ≤ best w s g := by
  cases b <;> simp [blockScore, best] <;> omega

theorem selected_le (w : α → Nat) (s : Nat) (gs : List (Block α)) (c : Block α → Bool) :
    selected w s c gs ≤ total w s gs := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.add_le_add (block_le w s g (c g)) ih

theorem strict_loss (w : α → Nat) (s : Nat) (gs : List (Block α)) (c : Block α → Bool)
    (diff : ∃ g ∈ gs, c g ≠ chooseBases w s g ∧
      g.copies * s ≠ mass (weight w s) (leftPart g)) :
    selected w s c gs < total w s gs := by
  induction gs with
  | nil => simp at diff
  | cons g gs ih =>
    obtain ⟨h, hh, hc, hn⟩ := diff
    rcases mem_cons.mp hh with hg | hh
    · subst h
      have hb : blockScore w s (c g) g < best w s g := by
        unfold chooseBases at hc
        cases he : c g <;> simp [he] at hc <;> simp [blockScore, best] <;> omega
      exact Nat.add_lt_add_of_lt_of_le hb (selected_le w s gs c)
    · exact Nat.add_lt_add_of_le_of_lt (block_le w s g (c g)) (ih ⟨h, hh, hc, hn⟩)

/-- Distinct chamber signs yield distinct linear score functions, even when
integer combinations of their block vectors may have accidental relations. -/
theorem different_supports (w : α → Nat) (s : Nat) (w' : α → Nat) (s' : Nat)
    (gs : List (Block α))
    (diff : ∃ g ∈ gs, chooseBases w' s' g ≠ chooseBases w s g ∧
      g.copies * s ≠ mass (weight w s) (leftPart g)) :
    ¬ (∀ v t, selected v t (chooseBases w s) gs = selected v t (chooseBases w' s') gs) := by
  intro he
  have h := he w s
  rw [chosen_total] at h
  have := strict_loss w s gs (chooseBases w' s') diff
  omega

def massInt (f : β → Int) : List β → Int
  | [] => 0
  | a :: xs => f a + massInt f xs

/-- Repeat coordinate i according to its normal coefficient. An entry stores
the scaled center K r_i and the direction x_i. Here h is x_d. -/
theorem chart_identity (h last : Int) (coords : List (Int × Int)) :
    massInt (fun p => p.1 * h + p.2) coords -
      (massInt Prod.fst coords - last) * h =
      massInt Prod.snd coords + last * h := by
  have aux : massInt (fun p => p.1 * h + p.2) coords =
      massInt Prod.fst coords * h + massInt Prod.snd coords := by
    induction coords with
    | nil => simp [massInt]
    | cons a l ih => simp only [massInt, ih, Int.add_mul]; omega
  rw [aux, Int.sub_mul]
  omega

end ParametricAlignment
