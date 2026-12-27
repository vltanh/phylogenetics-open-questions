module
public import ThetaPorts

@[expose] public section
namespace NetworkDistances
open Port
abbrev PieceV := Fin 5 ⊕ Unit
def pin (p : Port) : PieceV := .inl (portID p)
def budTip : PieceV := .inr ()
def piece (c : Shape) : SimpleGraph PieceV := bridge (localGraph c) ⊥ (portID bud) ()

private theorem piece_across (d : End) (c : Shape) (a b : Port) :
    Extreme d (spectrum (piece c) (pin a) (pin b)) (price d c a b) := by
  unfold piece pin
  rw [spectrum_inside_left];exact ports ..

private theorem piece_bud (d : End) (c : Shape) (a:Port) :
    Extreme d (spectrum (piece c) (pin a) budTip) (price d c a bud + 1) := by
  unfold piece pin budTip; rw [spectrum_bridge]
  simpa using extreme_series (ports d c a bud) (extreme_self d (⊥:SimpleGraph Unit) ())

private theorem piece_out (d : End) (c : Shape) :
    Extreme d (spectrum (piece c) budTip (pin right)) (price d c bud right + 1) := by
  rw [spectrum_comm]
  have eq (d : End) (c:Shape) : price d c right bud=price d c bud right := by
    cases d <;> cases c <;> decide
  rw [←eq];exact piece_bud ..

def Sites : ℕ → Type | 0 => Unit | n+1 => PieceV ⊕ Sites n
def Word : ℕ → Type | 0 => Unit | n+1 => Shape × Word n
/-- One bud per module, followed by the right terminal leaf. -/
def Mark : ℕ → Type | 0 => Unit | n+1 => Option (Mark n)

def entry : (n:ℕ) → Sites n | 0 => () | _+1 => Sum.inl (pin left)
def terminal : (n:ℕ) → Mark n | 0 => () | n+1 => some (terminal n)

def vertex : (n:ℕ) → Mark n → Sites n
  | 0,_ => ()
  | _+1,none => Sum.inl budTip
  | n+1,some j => Sum.inr (vertex n j)

def chain : (n:ℕ) → Word n → SimpleGraph (Sites n)
  | 0,_ => ⊥
  | n+1,w => bridge (piece w.1) (chain n w.2) (pin right) (entry n)

def fromEntry (d:End) : (n:ℕ) → Word n → Mark n → ℕ
  | 0,_,_ => 0
  | _+1,w,none => price d w.1 left bud + 1
  | n+1,w,some j => price d w.1 left right + 1 + fromEntry d n w.2 j

def between (d:End) : (n:ℕ) → Word n → Mark n → Mark n → ℕ
  | 0,_,_,_ => 0
  | _+1,_,none,none => 0
  | n+1,w,none,some j => (price d w.1 bud right + 1)+1+fromEntry d n w.2 j
  | n+1,w,some j,none => (price d w.1 bud right + 1)+1+fromEntry d n w.2 j
  | n+1,w,some i,some j => between d n w.2 i j

theorem entry_extreme (d:End) (n) (w:Word n) (j:Mark n) :
    Extreme d (spectrum (chain n w) (entry n) (vertex n j)) (fromEntry d n w j) := by
  induction n with
  | zero => exact extreme_self d _ _
  | succ n ih =>
    cases j with
    | none =>
      change Extreme d (spectrum (bridge _ _ _ _) (.inl (pin left)) (.inl budTip)) _
      rw [spectrum_inside_left]; exact piece_bud ..
    | some j =>
      change Extreme d (spectrum (bridge _ _ _ _) (.inl (pin left)) (.inr (vertex n j))) _
      rw [spectrum_bridge];exact extreme_series (piece_across ..) (ih w.2 j)

theorem pair_extreme (d:End) (n) (w:Word n) (i j:Mark n) :
    Extreme d (spectrum (chain n w) (vertex n i) (vertex n j)) (between d n w i j) := by
  induction n with
  | zero => exact extreme_self d _ _
  | succ n ih =>
    cases i <;> cases j with
    | none =>
      first
      | exact extreme_self d _ _
      | rw [spectrum_comm];change Extreme d (spectrum (bridge _ _ _ _) (.inl budTip) (.inr _)) _
        rw [spectrum_bridge]; exact extreme_series (piece_out ..) (entry_extreme ..)
    | some j =>
      first
      | change Extreme d (spectrum (bridge _ _ _ _) (.inl budTip) (.inr _)) _
        rw [spectrum_bridge]; exact extreme_series (piece_out ..) (entry_extreme ..)
      | change Extreme d (spectrum (bridge _ _ _ _) (.inr _) (.inr _)) _
        rw [spectrum_inside_right]; exact ih ..

/-- Attach the last missing pendant edge at the left end of the chain. -/
def graph (n : ℕ) (w : Word n) : SimpleGraph (Unit ⊕ Sites n) := bridge ⊥ (chain n w) () (entry n)
def label (n : ℕ) : Option (Mark n) → Unit ⊕ Sites n
  | none => .inl ()
  | some j => .inr (vertex n j)

def distance (d : End) (n : ℕ) (w : Word n) : Option (Mark n) → Option (Mark n) → ℕ
  | none,none => 0
  | none,some j | some j,none => 1 + fromEntry d n w j
  | some i,some j => between d n w i j

theorem literal_distances (d : End) (n) (w : Word n) (i j : Option (Mark n)) :
    Extreme d (spectrum (graph n w) (label n i) (label n j)) (distance d n w i j) := by
  cases i with
  | none =>
    cases j with
    | none => exact extreme_self ..
    | some j =>
      unfold graph label
      rw [spectrum_bridge];exact extreme_series (extreme_self d _ _) (entry_extreme d n w j)
  | some i =>
    cases j with
    | none =>
      rw [spectrum_comm];unfold graph label
      rw [spectrum_bridge];exact extreme_series (extreme_self d _ _) (entry_extreme d n w i)
    | some j =>
      unfold graph label;rw [spectrum_inside_right];exact pair_extreme ..

/-- Only the two rows at the terminal leaves are needed to read the word. -/
theorem decode (n : ℕ) (w w' : Word n)
    (near : ∀ i, fromEntry .low n w i=fromEntry .low n w' i)
    (far : ∀ i, between .low n w i (terminal n)=between .low n w' i (terminal n)) : w=w' := by
  induction n with
  | zero => cases w; cases w'; rfl
  | succ n ih =>
    obtain ⟨c,w⟩ := w;obtain ⟨e,w'⟩ := w'
    have h1 := near none
    have h2 := near (some (terminal n))
    have h3 := far none
    simp only [fromEntry,between,terminal] at h1 h2 h3
    have eq := local_decode c e (by omega) (by omega)
    subst e
    congr 1
    apply ih w w'
    · intro i;have := near (some i);simp only [fromEntry] at this; omega
    · intro i;exact far (some i)

private theorem max_price (c e:Shape) (a b:Port) : price .high c a b=price .high e a b := by simp [price]

theorem longest_rows (n) (w e : Word n) : ∀ i, fromEntry .high n w i=fromEntry .high n e i := by
  induction n with
  | zero => intro i;rfl
  | succ n ih =>
    rintro (_|j)
    · simp only [fromEntry,max_price w.1 e.1]
    · simp only [fromEntry,max_price w.1 e.1,ih w.2 e.2]

theorem longest_pairs (n) (w e:Word n) : ∀ i j, between .high n w i j=between .high n e i j := by
  induction n with
  | zero => intros;rfl
  | succ n ih =>
    rintro (_|i) (_|j) <;> simp only [between,max_price w.1 e.1,longest_rows n w.2 e.2,ih w.2 e.2]

theorem same_longest (n) (w e:Word n) (i j:Option (Mark n)) :
    distance .high n w i j=distance .high n e i j := by
  cases i <;> cases j <;> simp only [distance,longest_rows n w e,longest_pairs n w e]

theorem shortest_terminal_rows (n) (w e:Word n)
    (ls : ∀ j, distance .low n w none (some j) = distance .low n e none (some j))
    (rs : ∀ j, distance .low n w (some j) (some (terminal n)) =
       distance .low n e (some j) (some (terminal n))) : w=e :=
  decode n w e (fun j => Nat.add_left_cancel (ls j)) rs

end NetworkDistances
