import Mathlib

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

private theorem cube_pair_ite {n : ℕ} (a b : Bool) (u v : Cube n) (c : ℝ) :
    (if ((a, u) : Cube (n+1)) = (b, v) then c else 0) =
      (if a = b then (if u = v then c else 0) else 0) := by
  by_cases h : ((a,u) : Cube (n+1)) = (b,v)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
  · rw [if_neg h]
    split_ifs with hab huv
    · exact (h (by rw [hab, huv])).elim
    all_goals rfl

private theorem cube_base_ite (u v : Cube 0) (c : ℝ) :
    (if u = v then c else 0) = c := by
  have h : u = v := by cases u; cases v; rfl
  exact if_pos h

private theorem delta_pair {n : ℕ} (b : Bool) (u : Cube n) (c : ℝ) :
    delta (n+1) c (b,u) = if b = false then delta n c u else 0 := by
  unfold delta
  exact cube_pair_ite b false u (origin n) c

private theorem mask_pair {n : ℕ} (a b : Bool) (u v : Cube n) (c : ℝ) :
    maskDelta (n+1) (b,v) c (a,u) = if a = b then maskDelta n v c u else 0 := by
  unfold maskDelta
  exact cube_pair_ite a b u v c

theorem walsh_linear (n : ℕ) (a b : ℝ) (f g : Cube n → ℝ) (x : Cube n) :
    walsh n (fun y => a * f y + b * g y) x =
      a * walsh n f x + b * walsh n g x := by
  induction n with
  | zero => simp [walsh]
  | succ n ih =>
      rcases x with ⟨bit, x⟩
      cases bit with
      | false =>
          change walsh n (fun y => (a * f (false, y) + b * g (false, y)) +
              (a * f (true, y) + b * g (true, y))) x = _
          have h : (fun y => (a * f (false, y) + b * g (false, y)) +
                (a * f (true, y) + b * g (true, y))) =
              (fun y => a * (f (false, y) + f (true, y)) +
                b * (g (false, y) + g (true, y))) := by funext y; ring
          rw [h, ih]
          rfl
      | true =>
          change walsh n (fun y => (a * f (false, y) + b * g (false, y)) -
              (a * f (true, y) + b * g (true, y))) x = _
          have h : (fun y => (a * f (false, y) + b * g (false, y)) -
                (a * f (true, y) + b * g (true, y))) =
              (fun y => a * (f (false, y) - f (true, y)) +
                b * (g (false, y) - g (true, y))) := by funext y; ring
          rw [h, ih]
          rfl

theorem walsh_add (n : ℕ) (f g : Cube n → ℝ) (x : Cube n) :
    walsh n (fun y => f y + g y) x = walsh n f x + walsh n g x := by
  simpa using walsh_linear n 1 1 f g x

theorem walsh_sub (n : ℕ) (f g : Cube n → ℝ) (x : Cube n) :
    walsh n (fun y => f y - g y) x = walsh n f x - walsh n g x := by
  simpa [sub_eq_add_neg] using walsh_linear n 1 (-1) f g x

theorem walsh_double (n : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    walsh n (walsh n f) x = (2 : ℝ) ^ n * f x := by
  induction n with
  | zero => cases x; simp [walsh]
  | succ n ih =>
      rcases x with ⟨bit, x⟩
      cases bit with
      | false =>
          change walsh n (fun y =>
            walsh n (fun z => f (false, z) + f (true, z)) y +
            walsh n (fun z => f (false, z) - f (true, z)) y) x = _
          rw [walsh_add, ih, ih]
          simp only [pow_succ]
          ring
      | true =>
          change walsh n (fun y =>
            walsh n (fun z => f (false, z) + f (true, z)) y -
            walsh n (fun z => f (false, z) - f (true, z)) y) x = _
          rw [walsh_sub, ih, ih]
          simp only [pow_succ]
          ring

theorem walsh_constant (n : ℕ) (c : ℝ) (x : Cube n) :
    walsh n (fun _ => c) x = if x = origin n then (2 : ℝ) ^ n * c else 0 := by
  induction n generalizing c with
  | zero => rw [walsh, cube_base_ite]; simp
  | succ n ih =>
      rcases x with ⟨bit, x⟩
      cases bit with
      | false =>
          change walsh n (fun _ => c + c) x = _
          rw [ih]
          refine Eq.trans ?_ (cube_pair_ite false false x (origin n) ((2:ℝ) ^ (n+1) * c)).symm
          by_cases h : x = origin n <;> simp [h, pow_succ] <;> ring
      | true =>
          change walsh n (fun _ => c - c) x = _
          rw [ih]
          refine Eq.trans ?_ (cube_pair_ite true false x (origin n) ((2:ℝ) ^ (n+1) * c)).symm
          simp

theorem walsh_delta (n : ℕ) (c : ℝ) (x : Cube n) :
    walsh n (delta n c) x = c := by
  induction n with
  | zero => rw [walsh]; exact cube_base_ite () (origin 0) c
  | succ n ih =>
      rcases x with ⟨bit, x⟩
      cases bit <;> simpa [walsh, delta_pair] using ih x

theorem walsh_logSpectrum (n : ℕ) (t : Cube n → ℝ) (x : Cube n) :
    walsh n (logSpectrum n t) x =
      ((if x = origin n then (2 : ℝ) ^ n * walsh n t (origin n) else 0)
        - (2 : ℝ) ^ n * t x) / 2 := by
  have hfun : logSpectrum n t =
      (fun y => (1 / 2 : ℝ) * walsh n t (origin n) + (-1 / 2 : ℝ) * walsh n t y) := by
    funext y
    unfold logSpectrum
    ring
  rw [hfun, walsh_linear, walsh_constant, walsh_double]
  ring

theorem spectrum_positive (n : ℕ) (t : Cube n → ℝ) (x : Cube n) :
    0 < spectrum n t x := Real.exp_pos _

theorem spectrum_normalized (n : ℕ) (t : Cube n → ℝ) :
    spectrum n t (origin n) = 1 := by simp [spectrum, logSpectrum]

theorem recoverLog_origin (n : ℕ) (q : Cube n → ℝ) :
    recoverLog n q (origin n) = 0 := by simp [recoverLog]

theorem recoverLog_spectrum (n : ℕ) (t : Cube n → ℝ) (ht : t (origin n) = 0) :
    recoverLog n (spectrum n t) = t := by
  funext x
  by_cases hx : x = origin n
  · subst x
    simp [recoverLog, ht]
  · have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [recoverLog, hx, if_false, spectrum, Real.log_exp]
    rw [walsh_logSpectrum]
    simp only [hx, if_false, zero_sub]
    field_simp [hpow]
    <;> ring

theorem spectrum_injective (n : ℕ) (t u : Cube n → ℝ)
    (ht : t (origin n) = 0) (hu : u (origin n) = 0)
    (h : spectrum n t = spectrum n u) : t = u := by
  calc
    t = recoverLog n (spectrum n t) := (recoverLog_spectrum n t ht).symm
    _ = recoverLog n (spectrum n u) := congrArg (recoverLog n) h
    _ = u := recoverLog_spectrum n u hu

theorem recoverLog_decomposition (n : ℕ) (q : Cube n → ℝ) :
    recoverLog n q = fun x =>
      -(2 / (2 : ℝ) ^ n) * walsh n (fun y => Real.log (q y)) x +
      delta n ((2 / (2 : ℝ) ^ n) * walsh n (fun y => Real.log (q y)) (origin n)) x := by
  funext x
  by_cases h : x = origin n <;> simp [recoverLog, delta, h] <;> ring

theorem walsh_recoverLog (n : ℕ) (q : Cube n → ℝ) (x : Cube n) :
    walsh n (recoverLog n q) x = -2 * Real.log (q x) +
      (2 / (2 : ℝ) ^ n) * walsh n (fun y => Real.log (q y)) (origin n) := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [recoverLog_decomposition, walsh_add]
  have hs := walsh_linear n (-(2 / (2 : ℝ) ^ n)) 0
      (walsh n (fun y => Real.log (q y))) (fun _ => 0) x
  simp only [zero_mul, add_zero] at hs
  rw [hs, walsh_double, walsh_delta]
  field_simp [hpow]
  <;> ring

theorem spectrum_recoverLog (n : ℕ) (q : Cube n → ℝ)
    (hq : ∀ x, 0 < q x) (hzero : q (origin n) = 1) :
    spectrum n (recoverLog n q) = q := by
  funext x
  unfold spectrum logSpectrum
  rw [walsh_recoverLog, walsh_recoverLog, hzero, Real.log_one]
  have h : (-2 * 0 + (2 / (2 : ℝ) ^ n) * walsh n (fun y => Real.log (q y)) (origin n) -
      (-2 * Real.log (q x) + (2 / (2 : ℝ) ^ n) * walsh n (fun y => Real.log (q y)) (origin n))) / 2 =
      Real.log (q x) := by ring
  rw [h, Real.exp_log (hq x)]

theorem sparse_membership (n : ℕ) (allowed : Set (Cube n)) (q : Cube n → ℝ)
    (hq : ∀ x, 0 < q x) (hzero : q (origin n) = 1) :
    (∃ t : Cube n → ℝ, t (origin n) = 0 ∧ Supported n allowed t ∧ spectrum n t = q) ↔
      Supported n allowed (recoverLog n q) := by
  constructor
  · rintro ⟨t, ht, hs, rfl⟩
    rwa [recoverLog_spectrum n t ht]
  · intro hs
    exact ⟨recoverLog n q, recoverLog_origin n q, hs, spectrum_recoverLog n q hq hzero⟩

theorem admissible_sparse_membership (n : ℕ) (allowed : Set (Cube n)) (q : Cube n → ℝ)
    (hq : ∀ x, 0 < q x) (hzero : q (origin n) = 1) :
    (∃ t : Cube n → ℝ, t (origin n) = 0 ∧ Supported n allowed t ∧
      (∀ x, t x ≤ 0) ∧ spectrum n t = q) ↔
      Supported n allowed (recoverLog n q) ∧ (∀ x, recoverLog n q x ≤ 0) := by
  constructor
  · rintro ⟨t, ht, hs, hn, rfl⟩
    rw [recoverLog_spectrum n t ht]
    exact ⟨hs, hn⟩
  · rintro ⟨hs, hn⟩
    exact ⟨recoverLog n q, recoverLog_origin n q, hs, hn, spectrum_recoverLog n q hq hzero⟩

theorem character_origin (n : ℕ) (s : Cube n) : character n (origin n) s = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rcases s with ⟨b, s⟩; simp [character, origin, ih]

theorem walsh_shift (n : ℕ) (f : Cube n → ℝ) (s x : Cube n) :
    walsh n (fun y => f (xorCube n y s)) x = character n x s * walsh n f x := by
  induction n with
  | zero => cases x; cases s; simp [walsh, xorCube, character]
  | succ n ih =>
      rcases s with ⟨a, s⟩
      rcases x with ⟨b, x⟩
      cases a <;> cases b
      · simpa [walsh, xorCube, character] using ih (fun y => f (false, y) + f (true, y)) s x
      · simpa [walsh, xorCube, character] using ih (fun y => f (false, y) - f (true, y)) s x
      · simpa [walsh, xorCube, character, add_comm] using ih (fun y => f (true, y) + f (false, y)) s x
      · have h := ih (fun y => f (true, y) - f (false, y)) s x
        change walsh n (fun y => f (true, xorCube n y s) - f (false, xorCube n y s)) x =
          ((-1 : ℝ) * character n x s) * walsh n (fun y => f (false, y) - f (true, y)) x
        rw [h, walsh_sub, walsh_sub]
        ring

theorem flipStep_transform (n : ℕ) (s : Cube n) (r : ℝ) (p : Cube n → ℝ) (x : Cube n) :
    walsh n (flipStep n s r p) x =
      ((1 - r) + r * character n x s) * walsh n p x := by
  unfold flipStep
  rw [walsh_linear, walsh_shift]
  ring

theorem flipProcess_transform (n : ℕ) (channels : List (Cube n × ℝ)) (x : Cube n) :
    walsh n (flipProcess n channels) x = eigenProduct n channels x := by
  induction channels with
  | nil => simp [flipProcess, eigenProduct, walsh_delta]
  | cons sr rest ih =>
      rcases sr with ⟨s, r⟩
      simp only [flipProcess, flipStep_transform, ih, eigenProduct, List.map_cons, List.prod_cons]

theorem flipProcess_mass (n : ℕ) (channels : List (Cube n × ℝ)) :
    mass n (flipProcess n channels) = 1 := by
  unfold mass
  rw [flipProcess_transform]
  induction channels with
  | nil => simp [eigenProduct]
  | cons sr rest ih =>
      simp [eigenProduct, character_origin] at *

theorem flipProcess_nonnegative (n : ℕ) (channels : List (Cube n × ℝ))
    (h : ∀ sr ∈ channels, 0 ≤ sr.2 ∧ sr.2 ≤ 1) (x : Cube n) :
    0 ≤ flipProcess n channels x := by
  revert h
  induction channels generalizing x with
  | nil => intro h; simp [flipProcess, delta]; split_ifs <;> norm_num
  | cons sr rest ih =>
      intro h
      rcases sr with ⟨s, r⟩
      have hr := h (s, r) (by simp)
      have hrest : ∀ z ∈ rest, 0 ≤ z.2 ∧ z.2 ≤ 1 := by
        intro z hz
        exact h z (by simp [hz])
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (ih x hrest))
        (mul_nonneg hr.1 (ih (xorCube n x s) hrest))

theorem character_sign (n : ℕ) (x s : Cube n) :
    character n x s = 1 ∨ character n x s = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rcases x with ⟨a, x⟩
      rcases s with ⟨b, s⟩
      rcases ih x s with h | h <;> cases a <;> cases b <;> simp [character, h]

theorem walsh_maskDelta (n : ℕ) (s : Cube n) (c : ℝ) (x : Cube n) :
    walsh n (maskDelta n s c) x = c * character n x s := by
  induction n generalizing c with
  | zero => rw [walsh, character, mul_one]; exact cube_base_ite () s c
  | succ n ih =>
      rcases s with ⟨a, s⟩
      rcases x with ⟨b, x⟩
      cases a <;> cases b
      · simpa [walsh, mask_pair, character] using ih s c x
      · simpa [walsh, mask_pair, character] using ih s c x
      · simpa [walsh, mask_pair, character] using ih s c x
      · have hneg : (fun y => -maskDelta n s c y) = maskDelta n s (-c) := by
          funext y
          by_cases h : y = s <;> simp [maskDelta,h]
        simpa [walsh, mask_pair, character, hneg, mul_assoc] using ih s (-c) x

theorem spectrum_zero (n : ℕ) (x : Cube n) : spectrum n (fun _ => 0) x = 1 := by
  simp [spectrum, logSpectrum, walsh_constant]

theorem spectrum_add (n : ℕ) (f g : Cube n → ℝ) (x : Cube n) :
    spectrum n (fun y => f y + g y) x = spectrum n f x * spectrum n g x := by
  have h : logSpectrum n (fun y => f y + g y) x = logSpectrum n f x + logSpectrum n g x := by
    unfold logSpectrum
    rw [walsh_add, walsh_add]
    ring
  unfold spectrum
  rw [h, Real.exp_add]

theorem spectrum_maskDelta (n : ℕ) (s : Cube n) (c : ℝ) (x : Cube n) :
    spectrum n (maskDelta n s c) x =
      (1 - (1 - Real.exp c) / 2) + (1 - Real.exp c) / 2 * character n x s := by
  unfold spectrum logSpectrum
  rw [walsh_maskDelta, walsh_maskDelta, character_origin]
  rcases character_sign n x s with h | h
  · rw [h]
    simp
  · rw [h]
    have hc : (c * 1 - c * (-1)) / 2 = c := by ring
    rw [hc]
    ring

theorem logProcess_spectrum (n : ℕ) (channels : List (Cube n × ℝ)) :
    walsh n (logProcess n channels) = spectrum n (logParameters n channels) := by
  funext x
  unfold logProcess
  rw [flipProcess_transform]
  induction channels with
  | nil => simp [eigenProduct, logParameters, spectrum_zero]
  | cons st rest ih =>
      rcases st with ⟨s, t⟩
      change ((1 - (1 - Real.exp t) / 2) + (1 - Real.exp t) / 2 * character n x s) *
          eigenProduct n (rest.map (fun z => (z.1, (1 - Real.exp z.2) / 2))) x =
        spectrum n (fun y => maskDelta n s t y + logParameters n rest y) x
      rw [spectrum_add, spectrum_maskDelta, ih]

theorem logParameters_origin (n : ℕ) (channels : List (Cube n × ℝ))
    (h : ∀ st ∈ channels, st.1 ≠ origin n) : logParameters n channels (origin n) = 0 := by
  revert h
  induction channels with
  | nil => intro h; rfl
  | cons st rest ih =>
      intro h
      have hs := h st (by simp)
      have hr : ∀ z ∈ rest, z.1 ≠ origin n := by
        intro z hz
        exact h z (by simp [hz])
      rcases st with ⟨s, t⟩
      simp [logParameters, maskDelta, Ne.symm hs, ih hr]

theorem physical_recovery (n : ℕ) (channels : List (Cube n × ℝ))
    (h : ∀ st ∈ channels, st.1 ≠ origin n) :
    recoverLog n (walsh n (logProcess n channels)) = logParameters n channels := by
  rw [logProcess_spectrum]
  exact recoverLog_spectrum n _ (logParameters_origin n channels h)

theorem logProcess_nonnegative (n : ℕ) (channels : List (Cube n × ℝ))
    (h : ∀ st ∈ channels, st.2 ≤ 0) (x : Cube n) : 0 ≤ logProcess n channels x := by
  apply flipProcess_nonnegative
  intro sr hsr
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hsr
  have hexp0 := Real.exp_pos st.2
  have hexp1 : Real.exp st.2 ≤ 1 := Real.exp_le_one_iff.mpr (h st hst)
  constructor <;> dsimp <;> linarith

theorem logProcess_mass (n : ℕ) (channels : List (Cube n × ℝ)) :
    mass n (logProcess n channels) = 1 := flipProcess_mass n _

theorem k3p_recovery (a b c : ℝ) : k3pEig (k3pProb a b c) = ![a, b, c] := by
  funext i
  fin_cases i <;> simp [k3pEig, k3pProb] <;> ring

theorem k3p_probability_sum (a b c : ℝ) : ∑ i : Fin 4, k3pProb a b c i = 1 := by
  simp [Fin.sum_univ_succ, k3pProb]
  ring

theorem k3p_inverse (p : Fin 4 → ℝ) (hp : ∑ i : Fin 4, p i = 1) :
    k3pProb (k3pEig p 0) (k3pEig p 1) (k3pEig p 2) = p := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp
  funext i
  fin_cases i <;> simp [k3pProb, k3pEig] <;> linarith

theorem k3p_log_channels (u v w : ℝ) :
    ![(Real.log (Real.exp (u + w)) + Real.log (Real.exp (u + v)) -
        Real.log (Real.exp (v + w))) / 2,
      (Real.log (Real.exp (v + w)) + Real.log (Real.exp (u + v)) -
        Real.log (Real.exp (u + w))) / 2,
      (Real.log (Real.exp (v + w)) + Real.log (Real.exp (u + w)) -
        Real.log (Real.exp (u + v))) / 2] = ![u, v, w] := by
  funext i
  fin_cases i <;> simp [Real.log_exp] <;> ring

theorem k3p_stochastic_iff (a b c : ℝ) :
    (∀ i : Fin 4, 0 ≤ k3pProb a b c i) ↔
      0 ≤ 1 + a + b + c ∧ 0 ≤ 1 + a - b - c ∧
      0 ≤ 1 - a + b - c ∧ 0 ≤ 1 - a - b + c := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [k3pProb] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [k3pProb] <;> linarith

end PositiveSplitRecoveryChallenge
