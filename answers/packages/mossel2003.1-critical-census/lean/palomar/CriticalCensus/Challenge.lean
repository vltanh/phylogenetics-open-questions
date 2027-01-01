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

abbrev Family (d : ℕ) := ℕ → Level (d+1) → (Level (d+1) → ℝ) → ℝ

def variance {d : ℕ} (F : Family d) (b : ℕ) (π : Vec (d+1)) (h : ℕ)
    (u : Vec d) (i : Fin (d+1)) : ℝ :=
  let g := fun ys => dotProduct u (centered b π h ys)
  F h [i] (fun ys => g ys ^ 2) - (F h [i] g)^2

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

def Below {q : ℕ} (b : ℕ) (M : Channel q) : Prop :=
  ∀ z ∈ spectrum ℂ (M.map Complex.ofReal), z ≠ 1 → b * ‖z‖ ^ 2 ≤ 1

def AtBoundary {q : ℕ} (b : ℕ) (M : Channel q) : Prop :=
  ∃ z ∈ spectrum ℂ (M.map Complex.ofReal), z ≠ 1 ∧ b * ‖z‖ ^ 2 = 1

def transientMatrix {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) : Channel q := by
  classical
  exact fun i j => if i ∈ R ∨ j ∈ R then 0 else b * M i j

def restricted {q r : ℕ} (M : Channel q) (e : Fin r ↪ Fin q) : Channel r :=
  fun i j => M (e i) (e j)

end CriticalCensus

open CriticalCensus

namespace CriticalCensusChallenge

open scoped Classical
open Filter Topology

theorem census_solvable_iff {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M) (b : ℕ) :
    (∃ (i j : Fin (q+1)) (ℓ : ℝ), 0 < ℓ ∧
      Tendsto (fun n : ℕ => distance b M n i j) atTop (𝓝 ℓ)) ↔ ¬ Forgets b M Set.univ := by
  sorry

theorem census_nonreconstruction {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) :
    ¬ ∃ (i j : Fin (d+1)) (ℓ : ℝ), 0 < ℓ ∧
      Tendsto (fun n : ℕ => distance b M n i j) atTop (𝓝 ℓ) := by
  sorry

theorem irreducible_census {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) :
    Forgets b M Set.univ ∧
    (∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1)) ∧
    (AtBoundary b M → ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j) := by
  sorry

theorem irreducible_profile {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hs : Below b M) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  sorry

theorem census_classification {q d b : ℕ} {M : Channel q} {e : Fin (d+1) ↪ Fin q}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M (Set.range e))
    (hi : IrreducibleChannel (restricted M e)) :
    Forgets b M Set.univ ↔ Below b (restricted M e) ∧
      spectralBound (transientMatrix b M (Set.range e)) := by
  sorry

theorem strict_separation {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (i j : Fin q) (ε : ℝ), 0 < ε ∧ ∀ n : ℕ, ε ≤ distance b M n i j := by
  sorry

theorem stationary_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M)
    (hi : IrreducibleChannel M) : ∃ π, Stationary M π := by
  sorry

theorem positive_power {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hbound : Below b M) : Primitive M := by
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

theorem block_covariance {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    (∑ i, π i * variance (forest b M) b π h u i) =
      form (gramian (dual b M) (innovation M π) h) u := by
  sorry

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

theorem transient_threshold {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ spectralBound (transientMatrix b M R) := by
  sorry

theorem closed_class_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M) :
    ∃ (d : ℕ) (e : Fin (d+1) ↪ Fin q), Closed M (Set.range e) ∧
      IrreducibleChannel (restricted M e) := by
  sorry

theorem erasure_threshold {b : ℕ} (hb : 2 ≤ b) :
    Below b (erasure (1 / Real.sqrt b)) ∧ AtBoundary b (erasure (1 / Real.sqrt b)) ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  sorry

theorem half_l1 {d : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (b n : ℕ) (i j : Fin (d+1)) :
    distance b M n i j = (∑' c : Counts (d+1),
      |law b M n i (fun x => if x = c then 1 else 0) -
        law b M n j (fun x => if x = c then 1 else 0)|) / 2 := by
  sorry

end CriticalCensusChallenge
