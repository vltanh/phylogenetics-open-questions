module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace BlockAStar
open scoped BigOperators

variable {k : ℕ} {α : Type} [DecidableEq α]

abbrev Column (k : ℕ) (α : Type) := Fin k → Option α
abbrev Position (k : ℕ) := Fin k → ℕ
abbrev Shape (k : ℕ) := Fin k → ℕ

structure Model (k : ℕ) (α : Type) where
  rows : Fin k → List α
  bands : List (List α)
  error : ℚ
  sub : α → α → ℚ
  openCost : ℚ
  extendCost : ℚ

structure State (k : ℕ) where
  phase : ℕ
  pos : Position k
  shape : Shape k
  deriving DecidableEq

def Valid (m : Model k α) : Prop :=
  0 < k ∧ 0 ≤ m.error ∧ m.error < 1 ∧ 0 < m.openCost ∧
    0 < m.extendCost ∧ ∀ band ∈ m.bands, band ≠ []

def mismatch (x y : List α) : ℕ :=
  (x.zip y).countP (fun ab => decide (ab.1 ≠ ab.2))

def accepted (m : Model k α) (row : Fin k) (j start : ℕ) : Prop :=
  ∃ band, m.bands[j]? = some band ∧
    start + band.length ≤ (m.rows row).length ∧
    (mismatch (((m.rows row).drop start).take band.length) band : ℚ)
      ≤ m.error * band.length

def Placements (m : Model k α) (i : Fin k) (starts : ℕ → ℕ) : Prop :=
  (∀ j < m.bands.length, accepted m i j (starts j)) ∧
    ∀ j, j + 1 < m.bands.length →
      starts j + (m.bands[j]?.getD []).length ≤ starts (j + 1)

def FinishesAt (m : Model k α) (_i : Fin k) (starts : ℕ → ℕ)
    (phase p : ℕ) : Prop :=
  (∀ j < phase, starts j + (m.bands[j]?.getD []).length ≤ p) ∧
    ∀ j, phase ≤ j → j < m.bands.length → p ≤ starts j

def InCorridor (m : Model k α) (phase : ℕ) (p : Position k) : Prop :=
  phase ≤ m.bands.length ∧ ∀ i : Fin k,
    p i ≤ (m.rows i).length ∧
      ∃ starts, Placements m i starts ∧ FinishesAt m i starts phase (p i)

def LowerEnds (m : Model k α) (phase : ℕ) (lo : Position k) : Prop :=
  ∀ i, IsLeast {p : ℕ | p ≤ (m.rows i).length ∧
    ∃ starts, Placements m i starts ∧
      (∀ j < phase, starts j + (m.bands[j]?.getD []).length ≤ p)} (lo i)

def UpperStarts (m : Model k α) (phase : ℕ) (hi : Position k) : Prop :=
  ∀ i, IsGreatest {p : ℕ | p ≤ (m.rows i).length ∧
    ∃ starts, Placements m i starts ∧
      (∀ j, phase ≤ j → j < m.bands.length → p ≤ starts j)} (hi i)

def Origin : State k := ⟨0, fun _ => 0, fun _ => 0⟩

def Terminal (m : Model k α) (s : State k) : Prop :=
  s.phase = m.bands.length ∧ ∀ i, s.pos i = (m.rows i).length

def ordinalShape (raw : Shape k) : Shape k := fun i =>
  ((Finset.univ.image raw).filter (fun r => 0 < r ∧ r ≤ raw i)).card

def nextShape (shape : Shape k) (advance : Finset (Fin k)) : Shape k :=
  ordinalShape (fun i => if i ∈ advance then 1 + Finset.univ.sup shape else shape i)

def Ordinary (m : Model k α) (s t : State k)
    (cols : List (Column k α)) : Prop :=
  ∃ advance : Finset (Fin k), advance.Nonempty ∧
    (∀ i ∈ advance, s.pos i < (m.rows i).length) ∧ s.phase = t.phase ∧
    t.pos = (fun i => s.pos i + if i ∈ advance then 1 else 0) ∧
    t.shape = nextShape s.shape advance ∧
    cols = [fun i => if i ∈ advance then (m.rows i)[s.pos i]? else none]

def Band (m : Model k α) (s t : State k) (cols : List (Column k α)) : Prop :=
  ∃ band, m.bands[s.phase]? = some band ∧ (∀ i, accepted m i s.phase (s.pos i)) ∧
    t.phase = s.phase + 1 ∧ t.pos = (fun i => s.pos i + band.length) ∧
    t.shape = (fun _ => 0) ∧
    cols = (List.range band.length).map (fun d i => (m.rows i)[s.pos i + d]?)

def Step (m : Model k α) (s t : State k) (cols : List (Column k α)) : Prop :=
  InCorridor m s.phase s.pos ∧ InCorridor m t.phase t.pos ∧
    (Ordinary m s t cols ∨ Band m s t cols)

inductive Path (m : Model k α) : State k → State k → List (Column k α) → Prop
  | nil (s : State k) : Path m s s []
  | cons {s t u : State k} {edge rest : List (Column k α)} :
      Step m s t edge → Path m t u rest → Path m s u (edge ++ rest)

def Reads (m : Model k α) (cols : List (Column k α)) : Prop :=
  (∀ c ∈ cols, ∃ i, (c i).isSome) ∧
    ∀ i, cols.filterMap (fun c => c i) = m.rows i

def Witness (m : Model k α) (cols : List (Column k α)) : Prop :=
  ∃ starts : ℕ → ℕ,
    (∀ j, j + 1 < m.bands.length →
      starts j + (m.bands[j]?.getD []).length ≤ starts (j+1)) ∧
    ∀ j < m.bands.length, ∀ i,
      let band := m.bands[j]?.getD []
      let segment := (cols.drop (starts j)).take band.length
      let row := segment.filterMap (fun c => c i)
      row.length = band.length ∧ (mismatch row band : ℚ) ≤ m.error * band.length

inductive Mode where
  | equal | left | right
  deriving DecidableEq

def mode (a b : ℕ) : Mode :=
  if a > b then .left else if a < b then .right else .equal

def residueTime (i : Fin k) (clock : ℕ × ℕ) (col : Column k α) : ℕ × ℕ :=
  (clock.1 + 1, if (col i).isSome then clock.1 + 1 else clock.2)

def lastResidue (cols : List (Column k α)) (i : Fin k) : ℕ :=
  (cols.foldl (residueTime i) (0, 0)).2

def updateMode (incoming : Mode) (left right : Option α) : Mode :=
  match left, right with
  | none, none => incoming
  | some _, none => .left
  | none, some _ => .right
  | some _, some _ => .equal

def lastPairMode (cols : List (Column k α)) (i h : Fin k) : Mode :=
  cols.foldl (fun old col => updateMode old (col i) (col h)) .equal

def pairScore (m : Model k α) (i h : Fin k)
    (incoming : Mode) : List (Column k α) → ℚ
  | [] => 0
  | c :: cs =>
    match c i, c h with
    | none, none => pairScore m i h incoming cs
    | some x, some y => m.sub x y + pairScore m i h .equal cs
    | some _, none => m.extendCost + (if incoming = .left then 0 else m.openCost) +
        pairScore m i h .left cs
    | none, some _ => m.extendCost + (if incoming = .right then 0 else m.openCost) +
        pairScore m i h .right cs

def Score (m : Model k α) (s : State k) (cols : List (Column k α)) : ℚ :=
  ∑ i, ∑ h, if i < h then pairScore m i h (mode (s.shape i) (s.shape h)) cols else 0

def projectPair (m : Model k α) (i h : Fin k) : Model 2 α :=
  ⟨fun j => if j = 0 then m.rows i else m.rows h, m.bands, m.error,
    m.sub, m.openCost, m.extendCost⟩

def canonicalPairShape (incoming : Mode) : Shape 2 :=
  match incoming with
  | .equal => fun _ => 0
  | .left => fun j => if j = 0 then 1 else 0
  | .right => fun j => if j = 0 then 0 else 1

def pairState (s : State k) (i h : Fin k) : State 2 :=
  ⟨s.phase, (fun j => if j = 0 then s.pos i else s.pos h),
    canonicalPairShape (mode (s.shape i) (s.shape h))⟩

def CompletionCosts (m : Model k α) (s : State k) : Set ℚ :=
  {c : ℚ | ∃ t cols, Terminal m t ∧ Path m s t cols ∧ c = Score m s cols}

noncomputable def suffixCost (m : Model k α) (s : State k) : ℚ := by
  classical
  exact if h : ∃ c : ℚ, IsLeast (CompletionCosts m s) c then Classical.choose h else 0

noncomputable def pairBound (m : Model k α) (s : State k) : ℚ :=
  ∑ i, ∑ h, if i < h then suffixCost (projectPair m i h) (pairState s i h) else 0

noncomputable def freePairBound (m : Model k α) (s : State k) : ℚ :=
  pairBound {m with bands := []} {s with phase := 0}

def layerWidth (lo hi : Position k) : ℕ := ∑ i, (hi i - lo i)

end BlockAStar
-- END SHARED DEFINITIONS
