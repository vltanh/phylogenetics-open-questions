module

public import CriticalCensus.Model

@[expose] public noncomputable section

namespace CriticalCensus

def bell {d : ℕ} (V : Channel d) (z : Vec d) : ℝ :=
  Real.exp (-form V⁻¹ z / 2)

def density {d : ℕ} (V : Channel d) (z : Vec d) : ℝ :=
  bell V z / ∫ t : Vec d, bell V t

def average {d : ℕ} (V : Channel d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ z : Vec d, f z * density V (z - x)

def transition {d : ℕ} (B W : Channel d) (r : ℕ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  if r = 0 then f x else average (gramian B W r) f ((B ^ r).transpose.mulVec x)

def quadraticError {d : ℕ} (L : ℝ) (f : Vec d → ℝ) : Prop :=
  ∀ x, ∃ u : Vec d, ∀ w, |f (x+w) - f x - dotProduct u w| ≤ L * ‖w‖^2

def residual {d : ℕ} (b : ℕ) (π : Vec (d+1)) (θ : ℝ) (j : ℕ) (xs : Level (d+1)) : ℝ :=
  θ ^ j + (1 / ((j:ℝ)+1)^3 + ((j:ℝ)+1)^(2*(d+2)) *
    ∑ i, |(counts xs i : ℝ) / (b : ℝ)^j - π i|)

def reachableList {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ) (x y : Level q) : Prop :=
  0 < forest b M n x (fun t => if t = y then 1 else 0)

abbrev Noise (d : ℕ) := ℕ → Counts (d+1) → Vec d → ℝ

def blur {d : ℕ} (J : Noise d) (n : ℕ) (f : Vec d → ℝ) (c : Counts (d+1)) : ℝ :=
  ∫ z, f z * J n c z

def centroid {d : ℕ} (b : ℕ) (π : Vec (d+1)) (n : ℕ) (c : Counts (d+1)) : Vec d :=
  fun i => ((c i.castSucc : ℝ) - (b : ℝ)^n * π i.castSucc) / (Real.sqrt b)^n

def balanced {d : ℕ} (p : Vec d → ℝ) (x : Vec d) : Prop :=
  (∀ z, 0 ≤ p z) ∧ MeasureTheory.Integrable p ∧ (∫ z, p z) = 1 ∧
  ∀ u : Vec d, MeasureTheory.Integrable (fun z => dotProduct u (z-x) * p z) ∧
    (∫ z, dotProduct u (z-x) * p z) = 0

def occurs {d : ℕ} (F : Family d) (n : ℕ) (i : Fin (d+1)) (y : Level (d+1)) : Prop :=
  0 < F n [i] (fun t => if t = y then 1 else 0)

def independent {d : ℕ} (F : Family d) (b H : ℕ) : Prop :=
  ∀ n ≥ H,
    (∀ f, F n [] f = f []) ∧
    (∀ x y f, F n (x ++ y) f = F n x (fun u => F n y (fun v => f (u ++ v)))) ∧
    ∀ i, (∀ c, F n [i] (fun _ => c) = c) ∧
      (∀ a f g, F n [i] (fun t => a * f t + g t) = a * F n [i] f + F n [i] g) ∧
      (∀ f g, (∀ t : Level (d+1), t.length = b^n → f t ≤ g t) → F n [i] f ≤ F n [i] g)

def projected {d : ℕ} (xs : Level (d+1)) : Fin d → ℤ :=
  fun i => counts xs i.castSucc

def commonSpan {d : ℕ} (F : Family d) (H : ℕ) : Prop :=
  ∃ (S : Set (Fin d → ℤ)) (k : ℕ), 0 < k ∧ 0 ∈ S ∧
    (∀ a : Fin d, (fun i => if i = a then (k:ℤ) else 0) ∈ S) ∧
    ∀ n ≥ H, ∀ i,
      S ⊆ {s | ∃ y, occurs F n i y ∧ s = projected y} ∧
      {s | ∃ y, occurs F n i y ∧ s = projected y} ⊆ (AddSubgroup.closure S : Set (Fin d → ℤ))

def momentsMatch {d : ℕ} (F : Family d) (b H : ℕ) (π : Vec (d+1))
    (A V : ℕ → Channel d) : Prop :=
  ∀ h ≥ H, h ≤ 2*H → (V h).PosDef ∧
    (∀ j (xs : Level (d+1)), xs.length = b^j → ∀ u,
      F h xs (fun ys => dotProduct u (centered b π (j+h) ys)) =
        dotProduct u ((A h).mulVec (centered b π j xs))) ∧
    (∀ u, (∑ i, π i * variance F b π h u i) = form (V h) u)

def CellBounds {d : ℕ} (F : Family d) (b H : ℕ) (π : Vec (d+1))
    (θ C : ℝ) (J : Noise d) : Prop :=
  ∀ n ≥ H,
    (∀ c, let x := centroid b π n c
      balanced (J n c) x ∧ Measurable (J n c) ∧
      MeasureTheory.Integrable (fun z => ‖z-x‖^2 * J n c z) ∧
        (∫ z, ‖z-x‖^2 * J n c z) ≤ C * θ^n) ∧
    ∀ i j x y, occurs F n i x → occurs F n j y →
      ∀ z, 0 < J n (counts x) z → 0 < J n (counts y) z → counts x = counts y

def blend {d : ℕ} (F : Family d) (J : Noise d)
    (j h : ℕ) (xs : Level (d+1)) (z : Vec d) : ℝ :=
  F h xs (fun ys => J (j+h) (counts ys) z)

def weighted {d : ℕ} (p q : Vec d → ℝ) (x z : Vec d) : ℝ :=
  (1 + ‖z-x‖^2) * |p z - q z|

def SumEstimate {d : ℕ} (F : Family d) (b H : ℕ) (π : Vec (d+1))
    (A V : ℕ → Channel d)
    (θ C : ℝ) (J : Noise d) : Prop :=
  ∀ (j h : ℕ), H ≤ h → h ≤ 2*H → ∀ xs : Level (d+1), xs.length = b^j →
  let x := (A h).mulVec (centered b π j xs)
  let w := weighted (blend F J j h xs) (fun z => density (V h) (z-x)) x
  MeasureTheory.Integrable w ∧ (∫ z, w z) ≤ C * residual b π θ j xs

def FixedLatticeLimit (d : ℕ) : Prop :=
  ∀ (F : Family d) (b H : ℕ) (π : Vec (d+1)) (A V : ℕ → Channel d),
    0 < d → 2 ≤ b → 0 < H → (∀ i, 0 < π i) → (∑ i, π i = 1) →
    independent F b H → commonSpan F H → momentsMatch F b H π A V →
    ∃ (θ C : ℝ) (J : Noise d), 0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧
      CellBounds F b H π θ C J ∧ SumEstimate F b H π A V θ C J

def Cells {d : ℕ} (b H : ℕ) (M : Channel (d+1)) (π : Vec (d+1))
    (θ C : ℝ) (J : Noise d) : Prop :=
  CellBounds (forest b M) b H π θ C J

def mixture {d : ℕ} (b : ℕ) (M : Channel (d+1)) (J : Noise d)
    (j h : ℕ) (xs : Level (d+1)) (z : Vec d) : ℝ :=
  blend (forest b M) J j h xs z

def LocalLimit {d : ℕ} (b H : ℕ) (M : Channel (d+1)) (π : Vec (d+1))
    (θ C : ℝ) (J : Noise d) : Prop :=
  SumEstimate (forest b M) b H π (fun h => ((dual b M)^h).transpose)
    (gramian (dual b M) (innovation M π)) θ C J

def Centering {d : ℕ} (b : ℕ) (M : Channel (d+1)) (π : Vec (d+1))
    (θ C : ℝ) : Prop :=
  ∀ j i, forest b M j [i] (residual b π θ j) ≤ C / ((j:ℝ)+1)^3

def share {q : ℕ} (b n : ℕ) (a : Fin q) (xs : Level q) : ℝ :=
  (counts xs a : ℝ) / (b:ℝ)^n

def moment {q : ℕ} (b : ℕ) (M : Channel q) (a : Fin q) (z : ℝ)
    (n : ℕ) (i : Fin q) : ℝ :=
  forest b M n [i] (fun xs => (share b n a xs - z)^2)

def Critical {d : ℕ} (B : Channel d) : Prop :=
  ∃ z ∈ spectrum ℂ (B.map Complex.ofReal), ‖z‖ = 1

def lifted {d : ℕ} (v : Vec d) : Vec (d+1) :=
  Fin.lastCases 0 v

end CriticalCensus
