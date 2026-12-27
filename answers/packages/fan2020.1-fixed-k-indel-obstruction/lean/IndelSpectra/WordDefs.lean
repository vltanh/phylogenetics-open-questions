import Mathlib

/-! Definitions for suffix readers and integer word-count flows. -/

namespace IndelSpectra

def wordEnd {A S : Type*} (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => wordEnd step (step s a) w

def wordReward {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) : List A → G
  | [] => 0
  | a :: w => emit s a + wordReward step emit (step s a) w

def wordScan {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (w : List A) : S × G :=
  (wordEnd step s w, wordReward step emit s w)

/-- A block replacement with a state-independent reward increment. -/
structure WordReplacement (A G : Type*) where
  left : List A
  right : List A
  delta : G
  chosen : Bool

namespace WordReplacement

def selected {A G : Type*} (p : WordReplacement A G) : List A :=
  if p.chosen then p.right else p.left

def increment {A G : Type*} [Zero G] (p : WordReplacement A G) : G :=
  if p.chosen then p.delta else 0

end WordReplacement

/-- Indicator vector of one edge or state. -/
def basisCount {I : Type*} [DecidableEq I] (i : I) : I → ℤ :=
  fun j => if j = i then 1 else 0

/-- The edge counts of the literal run through a labelled directed graph. -/
def walkCounts {A S : Type*} [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A) : S × A → ℤ :=
  wordReward step (fun r a => basisCount (r, a)) s w

def flowBoundary {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (c : S × A → ℤ) (v : S) : ℤ :=
  ∑ e, c e * ((if v = e.1 then 1 else 0) - (if v = step e.1 e.2 then 1 else 0))

/-! The literal suffix reader for k-mers.  A state stores the preceding
`width = k - 1` letters in reverse order. -/

def suffixStepCore {A : Type*} (width : ℕ) (s : List A) (a : A) : List A :=
  (a :: s).take width

def SuffixState (A : Type*) (width : ℕ) := {s : List A // s.length = width}

def suffixStep {A : Type*} (width : ℕ) (s : SuffixState A width) (a : A) :
    SuffixState A width :=
  ⟨suffixStepCore width s.val a, by simp [suffixStepCore, s.property]⟩

def constantSuffix {A : Type*} (width : ℕ) (a : A) : SuffixState A width :=
  ⟨List.replicate width a, by simp⟩

/-- A suffix state followed by its next character is the literal k-word.
Using a coordinate feature as `feature` gives the projected spectrum reader. -/
def kmerEmission {A G : Type*} (width : ℕ) (feature : List A → G)
    (s : SuffixState A width) (a : A) : G := feature (s.val.reverse ++ [a])

end IndelSpectra
