import Realization

/-! Identification of direct transfer atoms from the full marginal law.
An atom stores its depth and mass. An indirect outcome draws from its own
old-pair law. The only separation condition concerns that old law's support. -/
namespace HGT.Decoder
noncomputable section

abbrev Atom := ℝ × ℝ
abbrev Law := List Atom

def atDepth (a : ℝ) : Law → ℝ
  | [] => 0
  | (t,w) :: xs => (if t = a then w else 0) + atDepth a xs

theorem atDepth_append (a : ℝ) (xs ys : Law) :
    atDepth a (xs ++ ys) = atDepth a xs + atDepth a ys := by
  induction xs with
  | nil => simp [atDepth]
  | cons z xs ih => simp [atDepth, ih, add_assoc]

inductive Outcome where
  | direct (depth mass : ℝ)
  | indirect (mass : ℝ) (old : Law)

def terms : Outcome → Law
  | .direct t w => [(t,w)]
  | .indirect w old => old.map (fun z => (z.1,w*z.2))

def mixture (r resident : ℝ) (events : List Outcome) : Law :=
  (r,resident) :: events.flatMap terms

def directMass (a : ℝ) : List Outcome → ℝ
  | [] => 0
  | .direct t w :: xs => (if t = a then w else 0) + directMass a xs
  | .indirect .. :: xs => directMass a xs

def admissible (T : ℝ) : Outcome → Prop
  | .direct t w => T < t ∧ 0 < w
  | .indirect _ old => ∀ z ∈ old, z.1 ≤ T

private theorem below_mass (a T w : ℝ) (h : T < a) (old : Law)
    (hb : ∀ z ∈ old, z.1 ≤ T) :
    atDepth a (old.map fun z => (z.1, w*z.2)) = 0 := by
  induction old with
  | nil => rfl
  | cons z xs ih =>
    have hz : z.1 ≠ a := ne_of_lt (lt_of_le_of_lt (hb z List.mem_cons_self) h)
    simp [atDepth, hz, ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))]

theorem threshold (r resident T a : ℝ) (hr : r ≤ T) (ha : T < a)
    (events : List Outcome) (h : ∀ e ∈ events, admissible T e) :
    atDepth a (mixture r resident events) = directMass a events := by
  have hr' : r ≠ a := ne_of_lt (lt_of_le_of_lt hr ha)
  simp only [mixture, atDepth, if_neg hr', zero_add]
  induction events with
  | nil => rfl
  | cons e xs ih =>
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases e with
    | direct t w => simp [terms, atDepth, directMass, hs]
    | indirect w old =>
      have hb := h (.indirect w old) List.mem_cons_self
      simp [terms, atDepth_append, below_mass a T w ha old hb, directMass, hs]

end
end HGT.Decoder
