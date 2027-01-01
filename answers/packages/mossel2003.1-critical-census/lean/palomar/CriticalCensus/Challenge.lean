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

def BlockEstimate {d : ℕ} (b H : ℕ) (M : Channel (d+1)) (π : Vec (d+1))
    (θ C : ℝ) (decode : ℕ → Vec d → Counts (d+1)) : Prop :=
  ∀ (j h : ℕ), H ≤ h → h ≤ 2*H → ∀ xs : Level (d+1), xs.length = b^j →
  ∀ g : Vec d → ℝ, box g → ∀ L : ℝ, 0 ≤ L →
  (quadraticError L g ∨
    (L = 1 ∧ ∃ f, box f ∧ g = fun z => f (decode (j+h) z))) →
  |forest b M h xs (fun ys => g (centered b π (j+h) ys)) -
    transition (dual b M) (innovation M π) h g (centered b π j xs)| ≤
    C * L * residual b π θ j xs

def Centering {d : ℕ} (b : ℕ) (M : Channel (d+1)) (π : Vec (d+1))
    (θ C : ℝ) : Prop :=
  ∀ j i, forest b M j [i] (residual b π θ j) ≤ C / ((j:ℝ)+1)^3

def Decodes {d : ℕ} (b H : ℕ) (M : Channel (d+1)) (π : Vec (d+1))
    (decode : ℕ → Vec d → Counts (d+1)) : Prop :=
  (∀ n f, box f → Measurable (f ∘ decode n)) ∧
  ∀ n ≥ H, ∀ i f, box f → law b M n i f =
    forest b M n [i] (fun ys => f (decode n (centered b π n ys)))

def GaussianRules {d : ℕ} (B W : Channel d) (H : ℕ) (C : ℝ) : Prop :=
  (∀ r, H ≤ r → ∀ f, box f → Measurable f → box (transition B W r f)) ∧
  (∀ h ≥ H, ∀ r ≥ H, ∀ f, box f → Measurable f →
    transition B W h (transition B W r f) = transition B W (h+r) f) ∧
  (∀ K : ℝ, 0 < K → leverage B W H K → ∀ r ≥ H, ∀ f, box f → Measurable f →
    quadraticError (C * K / ((r:ℝ)+1)) (transition B W r f)) ∧
  (∀ K : ℝ, 0 < K → leverage B W H K → ∀ r ≥ H, ∀ f, box f → Measurable f → ∀ x y,
    |transition B W r f x - transition B W r f y| ≤
       C * Real.sqrt K * ‖x - y‖ / Real.sqrt ((r:ℝ)+1))

def PairProfile {d : ℕ} (B W : Channel d) (r : ℕ) (x y : Vec d) : ℝ :=
  let t := Real.sqrt (form (gramian B W r)⁻¹ ((B ^ r).transpose.mulVec (x-y))) / 2
  2 * (∫ z : ℝ in Set.Iic t, Real.exp (-(z^2)/2) / Real.sqrt (2 * Real.pi)) - 1

def RoundedProfile {d : ℕ} (b H : ℕ) (B W : Channel d) (π : Vec (d+1))
    (C : ℝ) (decode : ℕ → Vec d → Counts (d+1)) : Prop :=
  ∀ n ≥ H, ∀ i j : Fin (d+1),
  let x := centered b π 0 [i]
  let y := centered b π 0 [j]
  let discrepancy := fun f : Counts (d+1) → ℝ =>
    |transition B W n (f ∘ decode n) x - transition B W n (f ∘ decode n) y|
  (∀ f, box f → discrepancy f ≤ PairProfile B W n x y) ∧
  ∃ f, box f ∧ PairProfile B W n x y ≤ discrepancy f + C / ((n:ℝ)+1)

def erasure (p : ℝ) : Channel 2 :=
  fun i j => if i = 0 then (if j = 0 then p else 1 - p) else (if j = 0 then 0 else 1)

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

theorem census_gaussian {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i f, box f →
      |law b M n i f - transition (dual b M) (innovation M π) n (f ∘ decode n)
        (centered b π 0 [i])| ≤ D / ((n:ℝ)+1) := by
  sorry

theorem census_rate {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1) := by
  sorry

theorem census_forgets {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    Forgets b M Set.univ := by
  sorry

theorem census_profile {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C)
    (hR : RoundedProfile b H (dual b M) (innovation M π) π C decode) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  sorry

theorem centered_defects {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ : ℝ} (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M)
    (hs : Stationary M π) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ D : ℝ, 0 < D ∧ Centering b M π θ D := by
  sorry

theorem critical_distance {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C)
    (hR : RoundedProfile b H (dual b M) (innovation M π) π C decode)
    (hcrit : AtBoundary b M) :
    ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j := by
  sorry

theorem transient_threshold {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ spectralBound (transientMatrix b M R) := by
  sorry

end CriticalCensusChallenge
