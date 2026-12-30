module

public import QuartetBlob.Model

set_option autoImplicit false

@[expose] public section

namespace QuartetBlob

variable {n : ℕ}

open Finset

abbrev Chord := ℕ × ℕ

abbrev Drawing := Finset Chord

abbrev Support (n : ℕ) := Finset (Key n)

def FullRange (n cap : ℕ) := cap + 2 = 2*n ∨ cap + 1 = 2*n

def Border (a b : ℕ) := b = a+1 ∨ (a % 2 = 0 ∧ b = a+2)

def Legal (cap a b : ℕ) := a%2 = 1 ∨ b%2 = 1 ∨ (a = 0 ∧ b = cap)

inductive Region (cap : ℕ) : ℕ → ℕ → Drawing → ℕ → Prop
  | border {a b} (h : Border a b) : Region cap a b {(a,b)} 1
  | join {a b c : ℕ} {L R : Drawing} {j k : ℕ}
      (first : Region cap a c L j) (second : Region cap c b R k)
      (ok : Legal cap a b) : Region cap a b (insert (a,b) (L ∪ R)) (j+k)

def Polygon (n : ℕ) (P : Drawing) (k : ℕ) :=
  ∃ cap, FullRange n cap ∧ Region cap 0 cap P k

abbrev Switch := ℕ → Bool

def lift (w : Switch) (a : ℕ) := a/2 + if a%2 = 1 ∧ w a then 1 else 0

variable [NeZero n]

def pos (n : ℕ) [NeZero n] (i : ℕ) : Gap n := if h : i<n then ⟨i,h⟩ else 0

def face (n : ℕ) [NeZero n] (w : Switch) (d : Chord) : Key n :=
  key (pos n (lift w d.1)) (pos n (lift w d.2))

noncomputable def imageAt (n : ℕ) [NeZero n] (w : Switch) (P : Drawing) : Support n := by
  classical
  exact (P.image (face n w)).filter nontrivial

noncomputable def imageSet (n : ℕ) [NeZero n] (P : Drawing) : Support n := by
  classical
  exact univ.filter fun e => ∃ w : Switch, e ∈ imageAt n w P

def fromChoices (P : Drawing) (a b c d : Gap n) :=
  ∃ w, displayed (imageAt n w P) a b c d

def between (a x : Gap n) : ℕ :=
  if a ≤ x then x.val - a.val else n + x.val - a.val

def Turn (a b c d : Gap n) :=
  0 < between a b ∧ between a b < between a c ∧ between a c < between a d

def Near (a c : Gap n) :=
  a ≠ c ∧ (c = nextGap a ∨ c = predecessor a)

abbrev Oracle (X : Type) := X → X → X → X → Prop

def Opposite {X : Type} (q : Oracle X) (a c : X) :=
  ∃ b d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    q a b c d ∧ q a d c b

def neighbors {X : Type} (q : Oracle X) (a c : X) := a ≠ c ∧ ¬ Opposite q a c

def Robust (s : Support n) :=
  (∀ e ∈ s, nontrivial e) ∧
  ∀ a b c d, Turn a b c d → ∀ f : Key n,
    ∃ e ∈ s, e ≠ f ∧ (separates e a b c d ∨ separates e a d c b)

omit [NeZero n]

def hybrids (P : Drawing) := (P.filter (fun d => d.2%2 = 1)).image (fun d => d.2/2)

def Spaced (a b c d : Gap n) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def copyAt (w : Switch) (x : Gap n) :=
  2*x.val + if w (2*x.val + 1) then 0 else 1

def coversCopy (w : Switch) (e : Chord) (x : Gap n) :=
  e.1 ≤ copyAt w x ∧ copyAt w x < e.2

def copyQuartet (P : Drawing) (w : Switch) (a b c d : Gap n) :=
  ∃ e ∈ P, (coversCopy w e a ∧ coversCopy w e b ∧
    ¬ coversCopy w e c ∧ ¬ coversCopy w e d) ∨
    (coversCopy w e c ∧ coversCopy w e d ∧
    ¬ coversCopy w e a ∧ ¬ coversCopy w e b)

end QuartetBlob
