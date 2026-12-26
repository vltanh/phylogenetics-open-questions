import PositiveSplitRecovery.Main

noncomputable section

namespace PositiveSplitRecoveryChallenge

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

theorem walsh_linear (n : ℕ) (a b : ℝ) (f g : Cube n → ℝ) (x : Cube n) :
    walsh n (fun y => a * f y + b * g y) x =
      a * walsh n f x + b * walsh n g x := by
  exact PositiveSplitRecovery.walsh_linear n a b f g x

theorem walsh_double (n : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    walsh n (walsh n f) x = (2 : ℝ) ^ n * f x := by
  exact PositiveSplitRecovery.walsh_double n f x

theorem walsh_constant (n : ℕ) (c : ℝ) (x : Cube n) :
    walsh n (fun _ => c) x = if x = origin n then (2 : ℝ) ^ n * c else 0 := by
  exact PositiveSplitRecovery.walsh_constant n c x

theorem walsh_maskDelta (n : ℕ) (s : Cube n) (c : ℝ) (x : Cube n) :
    walsh n (maskDelta n s c) x = c * character n x s := by
  exact PositiveSplitRecovery.walsh_maskDelta n s c x

theorem walsh_shift (n : ℕ) (f : Cube n → ℝ) (s x : Cube n) :
    walsh n (fun y => f (xorCube n y s)) x = character n x s * walsh n f x := by
  exact PositiveSplitRecovery.walsh_shift n f s x

theorem spectrum_positive (n : ℕ) (t : Cube n → ℝ) (x : Cube n) :
    0 < spectrum n t x := by
  exact PositiveSplitRecovery.spectrum_positive n t x

theorem spectrum_normalized (n : ℕ) (t : Cube n → ℝ) :
    spectrum n t (origin n) = 1 := by
  exact PositiveSplitRecovery.spectrum_normalized n t

theorem recoverLog_spectrum (n : ℕ) (t : Cube n → ℝ) (ht : t (origin n) = 0) :
    recoverLog n (spectrum n t) = t := by
  exact PositiveSplitRecovery.recoverLog_spectrum n t ht

theorem spectrum_recoverLog (n : ℕ) (q : Cube n → ℝ)
    (hq : ∀ x, 0 < q x) (hzero : q (origin n) = 1) :
    spectrum n (recoverLog n q) = q := by
  exact PositiveSplitRecovery.spectrum_recoverLog n q hq hzero

theorem spectrum_injective (n : ℕ) (t u : Cube n → ℝ)
    (ht : t (origin n) = 0) (hu : u (origin n) = 0)
    (h : spectrum n t = spectrum n u) : t = u := by
  exact PositiveSplitRecovery.spectrum_injective n t u ht hu h

theorem sparse_membership (n : ℕ) (allowed : Set (Cube n)) (q : Cube n → ℝ)
    (hq : ∀ x, 0 < q x) (hzero : q (origin n) = 1) :
    (∃ t : Cube n → ℝ, t (origin n) = 0 ∧ Supported n allowed t ∧ spectrum n t = q) ↔
      Supported n allowed (recoverLog n q) := by
  exact PositiveSplitRecovery.sparse_membership n allowed q hq hzero

theorem admissible_sparse_membership (n : ℕ) (allowed : Set (Cube n)) (q : Cube n → ℝ)
    (hq : ∀ x, 0 < q x) (hzero : q (origin n) = 1) :
    (∃ t : Cube n → ℝ, t (origin n) = 0 ∧ Supported n allowed t ∧
      (∀ x, t x ≤ 0) ∧ spectrum n t = q) ↔
      Supported n allowed (recoverLog n q) ∧ (∀ x, recoverLog n q x ≤ 0) := by
  exact PositiveSplitRecovery.admissible_sparse_membership n allowed q hq hzero

theorem flipProcess_transform (n : ℕ) (channels : List (Cube n × ℝ)) (x : Cube n) :
    walsh n (flipProcess n channels) x = eigenProduct n channels x := by
  exact PositiveSplitRecovery.flipProcess_transform n channels x

theorem logProcess_spectrum (n : ℕ) (channels : List (Cube n × ℝ)) :
    walsh n (logProcess n channels) = spectrum n (logParameters n channels) := by
  exact PositiveSplitRecovery.logProcess_spectrum n channels

theorem physical_recovery (n : ℕ) (channels : List (Cube n × ℝ))
    (h : ∀ st ∈ channels, st.1 ≠ origin n) :
    recoverLog n (walsh n (logProcess n channels)) = logParameters n channels := by
  exact PositiveSplitRecovery.physical_recovery n channels h

theorem logProcess_nonnegative (n : ℕ) (channels : List (Cube n × ℝ))
    (h : ∀ st ∈ channels, st.2 ≤ 0) (x : Cube n) : 0 ≤ logProcess n channels x := by
  exact PositiveSplitRecovery.logProcess_nonnegative n channels h x

theorem logProcess_mass (n : ℕ) (channels : List (Cube n × ℝ)) :
    mass n (logProcess n channels) = 1 := by
  exact PositiveSplitRecovery.logProcess_mass n channels

theorem k3p_recovery (a b c : ℝ) : k3pEig (k3pProb a b c) = ![a, b, c] := by
  exact PositiveSplitRecovery.k3p_recovery a b c

theorem k3p_probability_sum (a b c : ℝ) : ∑ i : Fin 4, k3pProb a b c i = 1 := by
  exact PositiveSplitRecovery.k3p_probability_sum a b c

theorem k3p_inverse (p : Fin 4 → ℝ) (hp : ∑ i : Fin 4, p i = 1) :
    k3pProb (k3pEig p 0) (k3pEig p 1) (k3pEig p 2) = p := by
  exact PositiveSplitRecovery.k3p_inverse p hp

theorem k3p_stochastic_iff (a b c : ℝ) :
    (∀ i : Fin 4, 0 ≤ k3pProb a b c i) ↔
      0 ≤ 1 + a + b + c ∧ 0 ≤ 1 + a - b - c ∧
      0 ≤ 1 - a + b - c ∧ 0 ≤ 1 - a - b + c := by
  exact PositiveSplitRecovery.k3p_stochastic_iff a b c

theorem k3p_log_channels (u v w : ℝ) :
    ![(Real.log (Real.exp (u + w)) + Real.log (Real.exp (u + v)) -
        Real.log (Real.exp (v + w))) / 2,
      (Real.log (Real.exp (v + w)) + Real.log (Real.exp (u + v)) -
        Real.log (Real.exp (u + w))) / 2,
      (Real.log (Real.exp (v + w)) + Real.log (Real.exp (u + w)) -
        Real.log (Real.exp (u + v))) / 2] = ![u, v, w] := by
  exact PositiveSplitRecovery.k3p_log_channels u v w

end PositiveSplitRecoveryChallenge
