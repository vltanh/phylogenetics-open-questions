module
public import PathPolynomial
@[expose] public section
namespace MultisetReconstruction
open NetworkDistances LevelTwo.SerialDiamonds
variable {V W : Type}

/-- Add t diamonds to the near end of a rooted exterior graph. -/
def Suffix (W : Type) : ℕ → Type | 0 => W | t+1 => Fin 4 ⊕ Suffix W t
def exposed (w : W) : (t : ℕ) → Suffix W t | 0 => w | _+1 => .inl 0
def old (w : W) : (t : ℕ) → Suffix W t | 0 => w | t+1 => .inr (old w t)
def withRun (H : SimpleGraph W) (v : W) : (t : ℕ) → SimpleGraph (Suffix W t)
  | 0 => H
  | t+1 => bridge diamond (withRun H v t) 1 (exposed v t)

theorem suffix_extreme (H : SimpleGraph W) (v y : W) (t : ℕ) (d : End) (k : ℕ)
    (h : Extreme d (spectrum H v y) k) :
    Extreme d (spectrum (withRun H v t) (exposed v t) (old y t)) (k+(span d+1)*t) := by
  induction t with
  | zero =>
    change Extreme d (spectrum H v y) (k+(span d+1)*0)
    simpa using h
  | succ t ih =>
    change Extreme d (spectrum (bridge diamond (withRun H v t) 1 (exposed v t))
      (.inl 0) (.inr (old y t))) _
    rw [spectrum_bridge]
    convert extreme_series (diamond_extreme d) ih using 1; ring

/-- Replacing one bridge by a serial run shifts each crossing extremum by
three or four per diamond, for arbitrary actual graphs on the two sides. -/
theorem inserted_extreme (G : SimpleGraph V) (H : SimpleGraph W) (x u : V) (v y : W)
    (t : ℕ) (d : End) (a b : ℕ)
    (ha : Extreme d (spectrum G x u) a) (hb : Extreme d (spectrum H v y) b) :
    Extreme d (spectrum (bridge G (withRun H v t) u (exposed v t)) (.inl x) (.inr (old y t)))
      ((a+1+b)+(span d+1)*t) := by
  rw [spectrum_bridge]
  convert extreme_series ha (suffix_extreme H v y t d b hb) using 1; omega

end MultisetReconstruction
