import Mathlib

noncomputable section

/-! Concrete Boolean spectra. No graph, rank, or inverse identity is assumed. -/
namespace PositiveSplitRecovery

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

instance cubeDecidableEq (n : ℕ) : DecidableEq (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
      letI : DecidableEq (Cube n) := ih
      exact inferInstanceAs (DecidableEq (Bool × Cube n))

def origin : (n : ℕ) → Cube n
  | 0 => ()
  | n + 1 => (false, origin n)

def xorCube : (n : ℕ) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n + 1, (a, x), (b, y) => (Bool.xor a b, xorCube n x y)

def character : (n : ℕ) → Cube n → Cube n → ℝ
  | 0, _, _ => 1
  | n + 1, (a, x), (b, y) => (if a && b then -1 else 1) * character n x y

def walsh : (n : ℕ) → (Cube n → ℝ) → Cube n → ℝ
  | 0, f, _ => f ()
  | n + 1, f, (false, x) => walsh n (fun y => f (false, y) + f (true, y)) x
  | n + 1, f, (true, x) => walsh n (fun y => f (false, y) - f (true, y)) x

def mass (n : ℕ) (f : Cube n → ℝ) : ℝ := walsh n f (origin n)

def delta (n : ℕ) (c : ℝ) (x : Cube n) : ℝ := if x = origin n then c else 0

def maskDelta (n : ℕ) (s : Cube n) (c : ℝ) (x : Cube n) : ℝ := if x = s then c else 0

def logSpectrum (n : ℕ) (t : Cube n → ℝ) (x : Cube n) : ℝ :=
  (walsh n t (origin n) - walsh n t x) / 2

noncomputable def spectrum (n : ℕ) (t : Cube n → ℝ) (x : Cube n) : ℝ :=
  Real.exp (logSpectrum n t x)

noncomputable def recoverLog (n : ℕ) (q : Cube n → ℝ) (x : Cube n) : ℝ :=
  if x = origin n then 0 else -(2 / (2 : ℝ) ^ n) * walsh n (fun y => Real.log (q y)) x

def Supported (n : ℕ) (allowed : Set (Cube n)) (t : Cube n → ℝ) : Prop :=
  ∀ x, x ∉ allowed → t x = 0

def flipStep (n : ℕ) (s : Cube n) (r : ℝ) (p : Cube n → ℝ) (x : Cube n) : ℝ :=
  (1 - r) * p x + r * p (xorCube n x s)

def flipProcess (n : ℕ) : List (Cube n × ℝ) → Cube n → ℝ
  | [] => delta n 1
  | (s, r) :: rest => flipStep n s r (flipProcess n rest)

def eigenProduct (n : ℕ) (channels : List (Cube n × ℝ)) (x : Cube n) : ℝ :=
  (channels.map (fun sr => (1 - sr.2) + sr.2 * character n x sr.1)).prod

def logParameters (n : ℕ) : List (Cube n × ℝ) → Cube n → ℝ
  | [] => fun _ => 0
  | (s, t) :: rest => fun x => maskDelta n s t x + logParameters n rest x

noncomputable def logProcess (n : ℕ) (channels : List (Cube n × ℝ)) : Cube n → ℝ :=
  flipProcess n (channels.map (fun st => (st.1, (1 - Real.exp st.2) / 2)))

def k3pProb (a b c : ℝ) : Fin 4 → ℝ :=
  ![(1 + a + b + c) / 4, (1 + a - b - c) / 4,
    (1 - a + b - c) / 4, (1 - a - b + c) / 4]

def k3pEig (p : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + p 1 - p 2 - p 3,
    p 0 - p 1 + p 2 - p 3,
    p 0 - p 1 - p 2 + p 3]

end PositiveSplitRecovery
