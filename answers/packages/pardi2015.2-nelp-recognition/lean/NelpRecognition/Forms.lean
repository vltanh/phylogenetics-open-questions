module

public import NelpRecognition.Inference

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {n : ℕ}

abbrev Form (n : ℕ) := ℚ × (Fin n → ℚ)

def value (u : Form n) (x : Fin n → ℝ) : ℝ :=
  u.1 + ∑ i, (u.2 i : ℝ) * x i

def atRat (u : Form n) (x : Fin n → ℚ) : ℚ :=
  u.1 + ∑ i, u.2 i * x i

def liftRat (x : Fin n → ℚ) (i : Fin n) : ℝ := x i

def signMatch (x y : ℝ) : Prop := (0 ≤ x ↔ 0 ≤ y) ∧ (x ≤ 0 ↔ y ≤ 0)

def part (u : Form (n+1)) : Form n := (u.1,fun i => u.2 i.succ)

def cut (u : Form (n+1)) : Form n :=
  (-u.1 / u.2 0,fun i => -u.2 i.succ / u.2 0)

def cuts (P : Finset (Form (n+1))) (M : ℚ) : Finset (Form n) :=
  insert (0,0) (insert (M,0) (P.image cut))

def lowerForms (P : Finset (Form (n+1))) (M : ℚ) : Finset (Form n) :=
  let C := cuts P M
  P.image part ∪ (C ×ˢ C).image (fun ab => ab.1 - ab.2)

def samples (M : ℚ) : (k : ℕ) → Finset (Form k) → Finset (Fin k → ℚ)
  | 0, _ => {0}
  | k+1, P =>
    let C := cuts P M
    (samples M k (lowerForms P M)).biUnion fun z =>
      (C ×ˢ C).image fun ab =>
        Fin.cons (α := fun _ => ℚ) ((atRat ab.1 z + atRat ab.2 z) / 2) z

def inRange (M : ℚ) (x : Fin n → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ M

def piece (s : Finset (Fin n)) : Form n :=
  (0,fun i => if i ∈ s then 1 else 0)

def queries (n : ℕ) (obs : Finset ℚ) : Finset (Form n) :=
  univ.image piece ∪ obs.image (fun d => (d,0))

def equations (n : ℕ) (obs : Finset ℚ) : Finset (Form n) :=
  let Q := queries n obs
  (Q ×ˢ Q).image fun uv => uv.1 - uv.2

def dictionary (n : ℕ) (obs : Finset ℚ) (M : ℚ) : Finset ℚ :=
  (samples M n (equations n obs)).biUnion fun y =>
    univ.image fun s : Finset (Fin n) => ∑ i ∈ s, y i

def allCodes {I J : Type} (P : Finset I) (pattern : I → J → Finset (Fin n))
    (x : Fin n → ℝ) : Finset (J → ℝ) :=
  P.image (fun i j => ∑ a ∈ pattern i j, x a)

end NelpRecognition
