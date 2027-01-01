module

public import Mathlib

@[expose] public noncomputable section

namespace CriticalCensus

abbrev Channel (q : ℕ) := Matrix (Fin q) (Fin q) ℝ
abbrev Level (q : ℕ) := List (Fin q)
abbrev Counts (q : ℕ) := Fin q → ℕ
abbrev Vec (q : ℕ) := Fin q → ℝ

def Stochastic {q : ℕ} (M : Channel q) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

def box {α : Type} (f : α → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

def counts {q : ℕ} (x : Level q) : Counts q := fun i => x.count i

def draw {q : ℕ} (M : Channel q) : Level q → (Level q → ℝ) → ℝ
  | [], f => f []
  | i :: xs, f => ∑ j, M i j * draw M xs (fun t => f (j :: t))

def offspring {q : ℕ} (b : ℕ) (xs : Level q) : Level q :=
  xs.flatMap (List.replicate b)

def forest {q : ℕ} (b : ℕ) (M : Channel q) :
    ℕ → Level q → (Level q → ℝ) → ℝ
  | 0, xs, f => f xs
  | n+1, xs, f => draw M (offspring b xs) (fun t => forest b M n t f)

def law {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ) (i : Fin q)
    (f : Counts q → ℝ) : ℝ :=
  forest b M n [i] (fun xs => f (counts xs))

def distance {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ) (i j : Fin q) : ℝ :=
  sSup {z : ℝ | ∃ f, box f ∧ z = |law b M n i f - law b M n j f|}

def Forgets {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ R, ∀ j ∈ R, distance b M n i j ≤ ε

def Closed {q : ℕ} (M : Channel q) (R : Set (Fin q)) : Prop :=
  ∀ i ∈ R, ∀ j, j ∉ R → M i j = 0

def live {q : ℕ} (R : Set (Fin q)) (x : Counts q) : ℝ := by
  classical
  exact if ∃ i, i ∉ R ∧ 0 < x i then 1 else 0

def survival {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q))
    (n : ℕ) (i : Fin q) : ℝ := law b M n i (live R)

def Extinct {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ i, survival b M R n i ≤ ε

def Expanding {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) : Prop :=
  ∃ u : Vec q, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧ (∀ i ∈ R, u i = 0) ∧
    ∀ i, 0 < u i → u i < b * (∑ j, M i j * u j)

def centered {d : ℕ} (b : ℕ) (π : Vec (d+1)) (j : ℕ) (x : Level (d+1)) : Vec d :=
  fun i => ((counts x i.castSucc : ℝ) - (b : ℝ)^j * π i.castSucc) / (Real.sqrt b)^j

def dual {d : ℕ} (b : ℕ) (M : Channel (d+1)) : Channel d :=
  fun i j => Real.sqrt b * (M i.castSucc j.castSucc - M (Fin.last d) j.castSucc)

def innovation {d : ℕ} (M : Channel (d+1)) (π : Vec (d+1)) : Channel d :=
  fun i j => ∑ a, π a * ((if i = j then M a i.castSucc else 0) -
    M a i.castSucc * M a j.castSucc)

def form {d : ℕ} (W : Channel d) (v : Vec d) : ℝ :=
  dotProduct v (W.mulVec v)

def gramian {d : ℕ} (B W : Channel d) (r : ℕ) : Channel d :=
  ∑ j ∈ Finset.range r, (B ^ j).transpose * W * B ^ j

def energy {d : ℕ} (B W : Channel d) (r : ℕ) (v : Vec d) : ℝ :=
  ∑ j ∈ Finset.range r, form W ((B ^ j).mulVec v)

def spectralBound {d : ℕ} (B : Channel d) : Prop :=
  ∀ z ∈ spectrum ℂ (B.map Complex.ofReal), ‖z‖ ≤ 1

def observed {d : ℕ} (B W : Channel d) (H : ℕ) : Prop :=
  (∀ v, 0 ≤ form W v) ∧ ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ^ 2 ≤ K * energy B W H v

def leverage {d : ℕ} (B W : Channel d) (H : ℕ) (K : ℝ) : Prop :=
  ∀ r ≥ H, ∀ v, ((r : ℝ) + 1) * ‖(B ^ r).mulVec v‖ ^ 2 ≤ K * energy B W r v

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
  θ ^ j + ∑ i, |(counts xs i : ℝ) / (b : ℝ)^j - π i|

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

abbrev Family (d : ℕ) := ℕ → Level (d+1) → (Level (d+1) → ℝ) → ℝ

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

def variance {d : ℕ} (F : Family d) (b : ℕ) (π : Vec (d+1)) (h : ℕ)
    (u : Vec d) (i : Fin (d+1)) : ℝ :=
  let g := fun ys => dotProduct u (centered b π h ys)
  F h [i] (fun ys => g ys ^ 2) - (F h [i] g)^2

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

def PairProfile {d : ℕ} (B W : Channel d) (r : ℕ) (x y : Vec d) : ℝ :=
  let t := Real.sqrt (form (gramian B W r)⁻¹ ((B ^ r).transpose.mulVec (x-y))) / 2
  2 * (∫ z : ℝ in Set.Iic t, Real.exp (-(z^2)/2) / Real.sqrt (2 * Real.pi)) - 1

def erasure (p : ℝ) : Channel 2 :=
  fun i j => if i = 0 then (if j = 0 then p else 1 - p) else (if j = 0 then 0 else 1)

def IrreducibleChannel {q : ℕ} (M : Channel q) : Prop :=
  ∀ i j, ∃ n : ℕ, 0 < (M^n) i j

def Primitive {q : ℕ} (M : Channel q) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ i j, 0 < (M ^ L) i j

def Stationary {q : ℕ} (M : Channel q) (π : Vec q) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ ∀ a, ∑ i, π i * M i a = π a

def share {q : ℕ} (b n : ℕ) (a : Fin q) (xs : Level q) : ℝ :=
  (counts xs a : ℝ) / (b:ℝ)^n

def moment {q : ℕ} (b : ℕ) (M : Channel q) (a : Fin q) (z : ℝ)
    (n : ℕ) (i : Fin q) : ℝ :=
  forest b M n [i] (fun xs => (share b n a xs - z)^2)

def Critical {d : ℕ} (B : Channel d) : Prop :=
  ∃ z ∈ spectrum ℂ (B.map Complex.ofReal), ‖z‖ = 1

def Below {q : ℕ} (b : ℕ) (M : Channel q) : Prop :=
  ∀ z ∈ spectrum ℂ (M.map Complex.ofReal), z ≠ 1 → b * ‖z‖ ^ 2 ≤ 1

def AtBoundary {q : ℕ} (b : ℕ) (M : Channel q) : Prop :=
  ∃ z ∈ spectrum ℂ (M.map Complex.ofReal), z ≠ 1 ∧ b * ‖z‖ ^ 2 = 1

def lifted {d : ℕ} (v : Vec d) : Vec (d+1) :=
  Fin.lastCases 0 v

def transientMatrix {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) : Channel q := by
  classical
  exact fun i j => if i ∈ R ∨ j ∈ R then 0 else b * M i j

def restricted {q r : ℕ} (M : Channel q) (e : Fin r ↪ Fin q) : Channel r :=
  fun i j => M (e i) (e j)

end CriticalCensus

open CriticalCensus

namespace CriticalCensusChallenge

open scoped Classical

theorem survival_step {q : ℕ} {b : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (n : ℕ) (i : Fin q) :
    survival b M R (n+1) i =
      1 - (1 - ∑ j, M i j * survival b M R n j)^b := by
  sorry

theorem extinction_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M R) :
    Extinct b M R ↔ ¬ Expanding b M R := by
  sorry

theorem census_reduction {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ Extinct b M R := by
  sorry

theorem critical_erasure {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) * ((1 / Real.sqrt b)^2) = 1 ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  sorry

theorem stride_control {d : ℕ} (hd : 0 < d) (B : Channel d) (hs : spectralBound B) :
    ∃ D : ℝ, 0 < D ∧ ∀ s n : ℕ, d * s ≤ n → ∀ v : Vec d,
      ‖(B ^ n).mulVec v‖ ^ 2 ≤
        D * ∑ p ∈ Finset.range d, ‖(B ^ (n - (p+1)*s)).mulVec v‖ ^ 2 := by
  sorry

theorem energy_identity {d : ℕ} (B W : Channel d) (r : ℕ) (v : Vec d) :
    energy B W r v = form (gramian B W r) v := by
  sorry

theorem control_energy {d : ℕ} (hd : 0 < d) (B W : Channel d) {H : ℕ}
    (hH : 0 < H) (hs : spectralBound B) (ho : observed B W H) :
    ∃ K : ℝ, 0 < K ∧ leverage B W H K := by
  sorry

theorem transient_threshold {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ spectralBound (transientMatrix b M R) := by
  sorry

theorem block_covariance {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    (∑ i, π i * variance (forest b M) b π h u i) =
      form (gramian (dual b M) (innovation M π) h) u := by
  sorry

theorem positive_power {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hbound : Below b M) : Primitive M := by
  sorry

theorem irreducible_census {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) (hCLT : FixedLatticeLimit d) :
    Forgets b M Set.univ ∧
    (∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1)) ∧
    (AtBoundary b M → ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j) := by
  sorry

theorem irreducible_profile {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hs : Below b M) (hCLT : FixedLatticeLimit d) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  sorry

theorem strict_separation {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (i j : Fin q) (ε : ℝ), 0 < ε ∧ ∀ n : ℕ, ε ≤ distance b M n i j := by
  sorry

theorem census_classification {q d b : ℕ} {M : Channel q} {e : Fin (d+1) ↪ Fin q}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M (Set.range e))
    (hi : IrreducibleChannel (restricted M e)) (hCLT : FixedLatticeLimit d) :
    Forgets b M Set.univ ↔ Below b (restricted M e) ∧
      spectralBound (transientMatrix b M (Set.range e)) := by
  sorry

end CriticalCensusChallenge
