import Mathlib

noncomputable section
namespace CertifiedInformationChallenge
open Finset Filter Topology

/- Canonical module: Defs.lean -/
/-!
Finite recurrences for the joint count experiment.  `d` is the number of
remaining coalescences, so the current sample has `d + 1` lineages.  `f` is
an event budget; every history counted in row `s` uses exactly `d + s`
events.  The recurrence is Griffiths--Tavare (1996), equation (9), at
constant population size.  The second coordinate propagates its derivative.
-/

abbrev Jet := ℝ × ℝ
def jzero : Jet := (0, 0)
def jone : Jet := (1, 0)
def jadd (x y : Jet) : Jet := (x.1 + y.1, x.2 + y.2)
def jscale (a : ℝ) (x : Jet) : Jet := (a * x.1, a * x.2)
def jmul (x y : Jet) : Jet := (x.1 * y.1, x.2 * y.1 + x.1 * y.2)
def jmix (a : ℝ) (x y : Jet) : Jet := jadd (jscale a x) (jscale (1-a) y)

def mutation (θ : ℝ) (j : ℕ) : Jet :=
  (θ / (θ + j), j / (θ + j)^2)
def coalescence (θ : ℝ) (j : ℕ) : Jet :=
  (j / (θ + j), -(j / (θ + j)^2))
def active (d r : ℕ) : ℝ := (r : ℝ) / (d + 2)
def both (d r : ℕ) : ℝ :=
  ((r * (r-1) : ℕ) : ℝ) / (((d+2) * (d+1) : ℕ) : ℝ)

def jointF (θ : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → Jet
  | _, 0, r, s, k => if r ≤ 1 ∧ s = 0 ∧ k = r then jone else jzero
  | 0, _+1, _, _, _ => jzero
  | f+1, d+1, r, s, k =>
      if r ≤ d+2 ∧ k ≤ r then
        jadd
          (jmul (coalescence θ (d+1))
            (jmix (both d r) (jointF θ f d (r-1) s k)
              (jointF θ f d r s k)))
          (match s with
          | 0 => jzero
          | s+1 => jmul (mutation θ (d+1))
              (jmix (active d r)
                (match k with
                | 0 => jzero
                | k+1 => jointF θ f (d+1) (r-1) s k)
                (jointF θ f (d+1) r s k)))
      else jzero

def siteF (θ : ℝ) : ℕ → ℕ → ℕ → Jet
  | _, 0, s => if s = 0 then jone else jzero
  | 0, _+1, _ => jzero
  | f+1, d+1, s =>
      jadd (jmul (coalescence θ (d+1)) (siteF θ f d s))
        (match s with
        | 0 => jzero
        | s+1 => jmul (mutation θ (d+1)) (siteF θ f (d+1) s))

def joint (θ : ℝ) (d s k : ℕ) : Jet := jointF θ (d+s) d (d+1) s k
def sites (θ : ℝ) (d s : ℕ) : Jet := siteF θ (d+s) d s

def C (θ : ℝ) (d : ℕ) : ℝ := ∑ j ∈ Finset.range d, 1 / (θ + (j+1))
def den (θ z : ℝ) (j : ℕ) : ℝ := (j : ℝ) + θ * (1-z)
def G (θ z : ℝ) (d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, ((j+1 : ℕ) : ℝ) / den θ z (j+1)
def L (θ z : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, θ*z / den θ z (j+1)
def V (θ z : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, θ*z*(θ+(j+1)) / (den θ z (j+1))^2
def U (θ z : ℝ) (d : ℕ) : ℝ := G θ z d * L θ z d
def H (θ z : ℝ) (d : ℕ) : ℝ := G θ z d * ((L θ z d)^2 + V θ z d)
def admissible (θ z : ℝ) : Prop := 0 < θ ∧ 1 < z ∧ z < 1 + 1/θ

def prefMoment (θ z : ℝ) (f d M power : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (M+1), (s : ℝ)^power * z^s * (siteF θ f d s).1
def moment (θ z : ℝ) (d M power : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (M+1), (s : ℝ)^power * z^s * (sites θ d s).1

def fisher (x : Jet) : ℝ := x.2^2 / x.1
def jointRow (θ : ℝ) (d s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d+2), fisher (joint θ d s k)
def siteRow (θ : ℝ) (d s : ℕ) : ℝ := fisher (sites θ d s)
def gainRow (θ : ℝ) (d s : ℕ) : ℝ := jointRow θ d s - siteRow θ d s
def partialInfo (a : ℕ → ℝ) (M : ℕ) : ℝ := ∑ s ∈ Finset.range (M+1), a s
noncomputable def fullInfo (a : ℕ → ℝ) : ℝ := sSup (Set.range (partialInfo a))
def envelope (θ : ℝ) (d s : ℕ) : ℝ :=
  (sites θ d s).1 * ((C θ d)^2 + (s : ℝ)^2 / θ^2)
def tailConstant (θ z : ℝ) (d : ℕ) : ℝ :=
  G θ z d * ((C θ d)^2 + ((L θ z d)^2 + V θ z d) / θ^2)
def errorBound (θ z : ℝ) (d M : ℕ) : ℝ := tailConstant θ z d / z^(M+1)
def alleleInfo (θ : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, ((j+1 : ℕ) : ℝ) / (θ * (θ+(j+1))^2)

/- Canonical module: Algebra.lean -/
open Finset

def Bracket (c u : ℝ) (x : Jet) : Prop :=
  0 ≤ x.1 ∧ -c*x.1 ≤ x.2 ∧ x.2 ≤ u*x.1

theorem bracket_zero (c u : ℝ) : Bracket c u jzero := by
  sorry

theorem bracket_add {c u : ℝ} {x y : Jet}
    (hx : Bracket c u x) (hy : Bracket c u y) : Bracket c u (jadd x y) := by
  sorry

theorem bracket_scale {c u a : ℝ} {x : Jet}
    (ha : 0 ≤ a) (hx : Bracket c u x) : Bracket c u (jscale a x) := by
  sorry

theorem bracket_mix {c u a : ℝ} {x y : Jet}
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : Bracket c u x) (hy : Bracket c u y) : Bracket c u (jmix a x y) := by
  sorry

theorem bracket_mutation {c u v a b : ℝ} {x : Jet}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbv : b ≤ (v-u)*a)
    (hx : Bracket c u x) : Bracket c v (jmul (a,b) x) := by
  sorry

theorem bracket_coalescence {c u a t : ℝ} {x : Jet}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hx : Bracket c u x) :
    Bracket (c+t) u (jmul (a,-t*a) x) := by
  sorry

theorem bracket_sum {ι : Type*} (s : Finset ι) {c u : ℝ} {x : ι → Jet}
    (hx : ∀ i ∈ s, Bracket c u (x i)) :
    Bracket c u (∑ i ∈ s, (x i).1, ∑ i ∈ s, (x i).2) := by
  sorry

theorem slope_zero {c u : ℝ} {x : Jet} (hx : Bracket c u x) (h : x.1 = 0) :
    x.2 = 0 := by
  sorry

theorem fisher_nonneg {x : Jet} (h : 0 ≤ x.1) : 0 ≤ fisher x := by
  sorry

theorem bracket_fisher {c u : ℝ} {x : Jet}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hx : Bracket c u x) :
    fisher x ≤ x.1 * (c^2+u^2) := by
  sorry

theorem fisher_coarsening {ι : Type*} (s : Finset ι) (x : ι → Jet)
    (hp : ∀ i ∈ s, 0 ≤ (x i).1)
    (hz : ∀ i ∈ s, (x i).1 = 0 → (x i).2 = 0) :
    fisher (∑ i ∈ s, (x i).1, ∑ i ∈ s, (x i).2) ≤
      ∑ i ∈ s, fisher (x i) := by
  sorry

theorem active_bounds {d r : ℕ} (hr : r ≤ d+2) :
    0 ≤ active d r ∧ active d r ≤ 1 := by
  sorry

theorem both_bounds {d r : ℕ} (hr : r ≤ d+2) :
    0 ≤ both d r ∧ both d r ≤ 1 := by
  sorry

theorem C_nonneg {θ : ℝ} (hθ : 0 < θ) (d : ℕ) : 0 ≤ C θ d := by
  sorry

theorem C_succ (θ : ℝ) (d : ℕ) : C θ (d+1) = C θ d + 1/(θ+(d+1)) := by
  sorry

theorem den_pos {θ z : ℝ} (h : admissible θ z) (j : ℕ) :
    0 < den θ z (j+1) := by
  sorry

theorem budget_nonneg {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    0 ≤ G θ z d ∧ 0 ≤ L θ z d ∧ 0 ≤ V θ z d ∧ 0 ≤ U θ z d ∧ 0 ≤ H θ z d := by
  sorry

def jetSum (N : ℕ) (x : ℕ → Jet) : Jet :=
  (∑ k ∈ range N, (x k).1, ∑ k ∈ range N, (x k).2)
def shift (x : ℕ → Jet) : ℕ → Jet
  | 0 => jzero
  | k+1 => x k

theorem jetSum_add (N : ℕ) (x y : ℕ → Jet) :
    jetSum N (fun k => jadd (x k) (y k)) = jadd (jetSum N x) (jetSum N y) := by
  sorry

theorem jetSum_scale (N : ℕ) (a : ℝ) (x : ℕ → Jet) :
    jetSum N (fun k => jscale a (x k)) = jscale a (jetSum N x) := by
  sorry

theorem jetSum_mul (N : ℕ) (a : Jet) (x : ℕ → Jet) :
    jetSum N (fun k => jmul a (x k)) = jmul a (jetSum N x) := by
  sorry

theorem jetSum_mix (N : ℕ) (a : ℝ) (x y : ℕ → Jet) :
    jetSum N (fun k => jmix a (x k) (y k)) = jmix a (jetSum N x) (jetSum N y) := by
  sorry

theorem jetSum_shift (N : ℕ) (x : ℕ → Jet) : jetSum (N+1) (shift x) = jetSum N x := by
  sorry

theorem jetSum_zero (N : ℕ) : jetSum N (fun _ => jzero) = jzero := by
  sorry

theorem jmix_self (a : ℝ) (x : Jet) : jmix a x x = x := by
  sorry

theorem jmix_zero (x y : Jet) : jmix 0 x y = y := by
  sorry

theorem jmix_one (x y : Jet) : jmix 1 x y = x := by
  sorry

theorem jointF_support (θ : ℝ) (f d r s k : ℕ) (hk : r < k) :
    jointF θ f d r s k = jzero := by
  sorry

theorem jointF_invalid (θ : ℝ) (f d r s k : ℕ) (hr : d+1 < r) :
    jointF θ f d r s k = jzero := by
  sorry

theorem jetSum_extend (x : ℕ → Jet) (r R : ℕ) (hr : r ≤ R)
    (hx : ∀ k, r < k → x k = jzero) : jetSum (R+1) x = jetSum (r+1) x := by
  sorry

theorem both_full (d : ℕ) : both d (d+2) = 1 := by
  sorry

theorem jointF_marginal (θ : ℝ) (f d r s : ℕ) (hr : r ≤ d+1) :
    jetSum (r+1) (jointF θ f d r s) = siteF θ f d s := by
  sorry

theorem jointF_bracket {θ : ℝ} (hθ : 0 < θ) (f d r s k : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (jointF θ f d r s k) := by
  sorry

theorem siteF_bracket {θ : ℝ} (hθ : 0 < θ) (f d s : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (siteF θ f d s) := by
  sorry

theorem jointF_stable (θ : ℝ) (f g d r s k : ℕ)
    (hf : d+s ≤ f) (hg : d+s ≤ g) :
    jointF θ f d r s k = jointF θ g d r s k := by
  sorry

theorem siteF_stable (θ : ℝ) (f g d s : ℕ)
    (hf : d+s ≤ f) (hg : d+s ≤ g) : siteF θ f d s = siteF θ g d s := by
  sorry

theorem joint_marginal (θ : ℝ) (d s : ℕ) :
    jetSum (d+2) (joint θ d s) = sites θ d s := by
  sorry

theorem joint_bracket {θ : ℝ} (hθ : 0 < θ) (d s k : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (joint θ d s k) := by
  sorry

theorem sites_bracket {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (sites θ d s) := by
  sorry

def IsJet (x : ℝ → Jet) (θ : ℝ) : Prop := HasDerivAt (fun t => (x t).1) (x θ).2 θ

theorem isJet_zero (θ : ℝ) : IsJet (fun _ => jzero) θ := by
  sorry

theorem isJet_one (θ : ℝ) : IsJet (fun _ => jone) θ := by
  sorry

theorem isJet_add {x y : ℝ → Jet} {θ : ℝ} (hx : IsJet x θ) (hy : IsJet y θ) :
    IsJet (fun t => jadd (x t) (y t)) θ := by
  sorry

theorem isJet_scale {x : ℝ → Jet} {θ : ℝ} (a : ℝ) (hx : IsJet x θ) :
    IsJet (fun t => jscale a (x t)) θ := by
  sorry

theorem isJet_mul {x y : ℝ → Jet} {θ : ℝ} (hx : IsJet x θ) (hy : IsJet y θ) :
    IsJet (fun t => jmul (x t) (y t)) θ := by
  sorry

theorem isJet_mix {x y : ℝ → Jet} {θ : ℝ} (a : ℝ)
    (hx : IsJet x θ) (hy : IsJet y θ) : IsJet (fun t => jmix a (x t) (y t)) θ := by
  sorry

theorem isJet_mutation {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    IsJet (fun t => mutation t j) θ := by
  sorry

theorem isJet_coalescence {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    IsJet (fun t => coalescence t j) θ := by
  sorry

theorem jointF_isJet {θ : ℝ} (hθ : 0 < θ) (f d r s k : ℕ) :
    IsJet (fun t => jointF t f d r s k) θ := by
  sorry

theorem joint_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (d s k : ℕ) :
    HasDerivAt (fun t => (joint t d s k).1) (joint θ d s k).2 θ := by
  sorry

theorem sites_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    HasDerivAt (fun t => (sites t d s).1) (sites θ d s).2 θ := by
  sorry

theorem budget_fixedpoint {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    G θ z (d+1) = (coalescence θ (d+1)).1 * G θ z d +
      (mutation θ (d+1)).1 * z * G θ z (d+1) ∧
    U θ z (d+1) = (coalescence θ (d+1)).1 * U θ z d +
      (mutation θ (d+1)).1 * z * (U θ z (d+1) + G θ z (d+1)) ∧
    H θ z (d+1) = (coalescence θ (d+1)).1 * H θ z d +
      (mutation θ (d+1)).1 * z *
        (H θ z (d+1) + 2*U θ z (d+1) + G θ z (d+1)) := by
  sorry

theorem prefMoment_terminal (θ z : ℝ) (f M : ℕ) :
    prefMoment θ z f 0 M 0 = 1 ∧ prefMoment θ z f 0 M 1 = 0 ∧
      prefMoment θ z f 0 M 2 = 0 := by
  sorry

theorem prefMoment_nofuel (θ z : ℝ) (d M p : ℕ) :
    prefMoment θ z 0 (d+1) M p = 0 := by
  sorry

theorem prefMoment_at_zero (θ z : ℝ) (f d : ℕ) :
    prefMoment θ z (f+1) (d+1) 0 0 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d 0 0 ∧
    prefMoment θ z (f+1) (d+1) 0 1 = 0 ∧
    prefMoment θ z (f+1) (d+1) 0 2 = 0 := by
  sorry

theorem prefMoment_step (θ z : ℝ) (f d M : ℕ) :
    prefMoment θ z (f+1) (d+1) (M+1) 0 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) 0 +
      (mutation θ (d+1)).1*z * prefMoment θ z f (d+1) M 0 ∧
    prefMoment θ z (f+1) (d+1) (M+1) 1 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) 1 +
      (mutation θ (d+1)).1*z *
        (prefMoment θ z f (d+1) M 1 + prefMoment θ z f (d+1) M 0) ∧
    prefMoment θ z (f+1) (d+1) (M+1) 2 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) 2 +
      (mutation θ (d+1)).1*z *
        (prefMoment θ z f (d+1) M 2 + 2*prefMoment θ z f (d+1) M 1 +
          prefMoment θ z f (d+1) M 0) := by
  sorry

theorem finite_moment_bounds {θ z : ℝ} (h : admissible θ z) (f d M : ℕ) :
    prefMoment θ z f d M 0 ≤ G θ z d ∧
    prefMoment θ z f d M 1 ≤ U θ z d ∧
    prefMoment θ z f d M 2 ≤ H θ z d := by
  sorry

theorem moment_eq_fuel (θ z : ℝ) (d M p : ℕ) :
    moment θ z d M p = prefMoment θ z (d+M) d M p := by
  sorry

theorem moment_bounds {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    moment θ z d M 0 ≤ G θ z d ∧
    moment θ z d M 1 ≤ U θ z d ∧
    moment θ z d M 2 ≤ H θ z d := by
  sorry

theorem envelope_nonneg {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ envelope θ d s := by
  sorry

theorem weighted_envelope_bound {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    (∑ s ∈ range (M+1), z^s * envelope θ d s) ≤ tailConstant θ z d := by
  sorry

theorem tail_envelope_bound {θ z : ℝ} (h : admissible θ z) (d M N : ℕ) :
    (∑ s ∈ (range (N+1)).filter (fun s => M < s), envelope θ d s) ≤
      errorBound θ z d M := by
  sorry

theorem row_information_bounds {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ siteRow θ d s ∧ siteRow θ d s ≤ jointRow θ d s ∧
      jointRow θ d s ≤ envelope θ d s := by
  sorry

theorem gain_row_bounds {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ gainRow θ d s ∧ gainRow θ d s ≤ envelope θ d s := by
  sorry

theorem error_nonneg {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    0 ≤ errorBound θ z d M := by
  sorry

theorem partialInfo_mono {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s) :
    Monotone (partialInfo a) := by
  sorry

theorem finite_certificate {θ z : ℝ} (h : admissible θ z) (d M N : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    partialInfo a N ≤ partialInfo a M + errorBound θ z d M := by
  sorry

theorem information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    partialInfo a M ≤ fullInfo a ∧
      fullInfo a ≤ partialInfo a M + errorBound θ z d M := by
  sorry

theorem error_tends_to_zero {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    Tendsto (fun M => errorBound θ z d M) atTop (𝓝 0) := by
  sorry

theorem partialInfo_tendsto {θ z : ℝ} (h : admissible θ z) (d : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    Tendsto (partialInfo a) atTop (𝓝 (fullInfo a)) := by
  sorry

theorem joint_information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (jointRow θ d) M ≤ fullInfo (jointRow θ d) ∧
    fullInfo (jointRow θ d) ≤ partialInfo (jointRow θ d) M + errorBound θ z d M := by
  sorry

theorem site_information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (siteRow θ d) M ≤ fullInfo (siteRow θ d) ∧
    fullInfo (siteRow θ d) ≤ partialInfo (siteRow θ d) M + errorBound θ z d M := by
  sorry

theorem gain_identity {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    fullInfo (gainRow θ d) = fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  sorry

theorem certified_gain {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (gainRow θ d) M ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) ∧
    fullInfo (jointRow θ d) - fullInfo (siteRow θ d) ≤
      partialInfo (gainRow θ d) M + errorBound θ z d M := by
  sorry

theorem baseline_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) (b : ℝ) :
    partialInfo (jointRow θ d) M - b ≤ fullInfo (jointRow θ d) - b ∧
    fullInfo (jointRow θ d) - b ≤
      partialInfo (jointRow θ d) M + errorBound θ z d M - b := by
  sorry

def threeLower (θ : ℝ) : ℝ :=
  4*θ^2*(3*θ+4)^2 /
    ((θ+1)^4*(θ+2)*(3*θ^2+9*θ+7)*(5*θ^2+17*θ+15)*(2*θ+3))

theorem three_row_formula {θ : ℝ} (hθ : 0 < θ) :
    gainRow θ 2 2 = threeLower θ := by
  sorry

theorem three_strict_gain {θ z : ℝ} (h : admissible θ z) :
    0 < threeLower θ ∧ threeLower θ ≤
      fullInfo (jointRow θ 2) - fullInfo (siteRow θ 2) := by
  sorry

theorem default_tilt_admissible {θ : ℝ} (hθ : 0 < θ) :
    admissible θ (1+1/(2*θ)) := by
  sorry

theorem exists_precision {θ z : ℝ} (h : admissible θ z) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ M, errorBound θ z d M < ε := by
  sorry

def layerStates (n : ℕ) : ℕ := ∑ i ∈ range (n+1), ∑ r ∈ range (i+1), (r+1)

theorem layer_state_bound (n : ℕ) : layerStates n ≤ (n+1)^3 := by
  sorry

theorem table_state_bound (n M : ℕ) :
    (M+1)*layerStates n ≤ (M+1)*(n+1)^3 := by
  sorry

def residual (x : Jet) (u : ℝ) : ℝ := (x.2 - u*x.1)^2 / x.1

theorem residual_eq {c b : ℝ} {x : Jet} (h : Bracket c b x) (u : ℝ) :
    residual x u = fisher x - 2*u*x.2 + u^2*x.1 := by
  sorry

theorem gain_decomposition {θ : ℝ} (hθ : 0 < θ) (d s : ℕ)
    (hq : 0 < (sites θ d s).1) :
    gainRow θ d s =
      ∑ k ∈ range (d+2), residual (joint θ d s k) ((sites θ d s).2 / (sites θ d s).1) := by
  sorry

theorem gain_witness {θ z : ℝ} (h : admissible θ z) (d s k : ℕ)
    (hk : k < d+2) (hq : 0 < (sites θ d s).1) (v : ℝ)
    (hv : 0 < v)
    (hd : v * (sites θ d s).1 ≤
      (joint θ d s k).2 - (sites θ d s).2 / (sites θ d s).1 * (joint θ d s k).1) :
    0 < (sites θ d s).1 * v^2 ∧
    (sites θ d s).1 * v^2 ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  sorry

theorem tilt_bound (a b a' b' L T : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1-T ≤ b) (hb1 : b ≤ 1)
    (hL : 0 < L) (hT : 0 ≤ T) (ht : T ≤ 1/2) (ht' : T ≤ L/8)
    (hda : L-T ≤ a') (hdb : b' ≤ T) :
    L/4 ≤ (a'*b-a*b') / b^2 := by
  sorry

theorem allele_witness (p l y u g : ℝ) (hp : 0 < p) (hl : 0 < l) (hlp : l ≤ p)
    (hg : 0 < g) (hy : y ≤ p*(u-g)) :
    0 < l*g^2 ∧ l*g^2 ≤ residual (p,y) u := by
  sorry

theorem strict_from_tilt {θ z : ℝ} (h : admissible θ z) (d s : ℕ)
    (hq : 0 < (sites θ d s).1) (a b a' b' L T : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1-T ≤ b) (hb1 : b ≤ 1)
    (hL : 0 < L) (hT : 0 ≤ T) (ht : T ≤ 1/2) (ht' : T ≤ L/8)
    (hda : L-T ≤ a') (hdb : b' ≤ T)
    (hd : ((joint θ d s (d+1)).2 -
          (sites θ d s).2 / (sites θ d s).1 * (joint θ d s (d+1)).1) /
          (sites θ d s).1 = (a'*b-a*b') / b^2) :
    0 < (sites θ d s).1 * (L/4)^2 ∧
    (sites θ d s).1 * (L/4)^2 ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  sorry

theorem covariance_pair (w f : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : Monotone f)
    (m N : ℕ) (hm : m ≤ N) :
    w 0*w m*(m : ℝ)*(f m-f 0) ≤
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        w i*w j*((j : ℝ)-i)*(f j-f i) := by
  sorry

def FieldJet (F : Subfield ℝ) (x : Jet) : Prop := x.1 ∈ F ∧ x.2 ∈ F

theorem fieldJet_zero (F : Subfield ℝ) : FieldJet F jzero := by
  sorry

theorem fieldJet_one (F : Subfield ℝ) : FieldJet F jone := by
  sorry

theorem fieldJet_add {F : Subfield ℝ} {x y : Jet}
    (hx : FieldJet F x) (hy : FieldJet F y) : FieldJet F (jadd x y) := by
  sorry

theorem fieldJet_mul {F : Subfield ℝ} {x y : Jet}
    (hx : FieldJet F x) (hy : FieldJet F y) : FieldJet F (jmul x y) := by
  sorry

theorem fieldJet_scale {F : Subfield ℝ} {a : ℝ} {x : Jet}
    (ha : a ∈ F) (hx : FieldJet F x) : FieldJet F (jscale a x) := by
  sorry

theorem fieldJet_mix {F : Subfield ℝ} {a : ℝ} {x y : Jet}
    (ha : a ∈ F) (hx : FieldJet F x) (hy : FieldJet F y) :
    FieldJet F (jmix a x y) := by
  sorry

theorem fieldJet_rates {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F) (j : ℕ) :
    FieldJet F (mutation θ j) ∧ FieldJet F (coalescence θ j) := by
  sorry

theorem fieldJet_jointF {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F)
    (f d r s k : ℕ) : FieldJet F (jointF θ f d r s k) := by
  sorry

theorem fieldJet_sites {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F) (d s : ℕ) :
    FieldJet F (sites θ d s) := by
  sorry

theorem fisher_mem {F : Subfield ℝ} {x : Jet} (hx : FieldJet F x) : fisher x ∈ F := by
  sorry

theorem endpoints_in_subfield {F : Subfield ℝ} {θ z : ℝ}
    (hθ : θ ∈ F) (hz : z ∈ F) (d M : ℕ) :
    partialInfo (jointRow θ d) M ∈ F ∧ partialInfo (siteRow θ d) M ∈ F ∧
    partialInfo (gainRow θ d) M ∈ F ∧ errorBound θ z d M ∈ F := by
  sorry

theorem rational_endpoints (θ z : ℚ) (d M : ℕ) :
    (∃ q : ℚ, (q : ℝ) = partialInfo (jointRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = partialInfo (siteRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = partialInfo (gainRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = errorBound θ z d M) := by
  sorry


end CertifiedInformationChallenge
