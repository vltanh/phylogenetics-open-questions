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
  simp [Bracket, jzero]

theorem bracket_add {c u : ℝ} {x y : Jet}
    (hx : Bracket c u x) (hy : Bracket c u y) : Bracket c u (jadd x y) := by
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  dsimp [Bracket, jadd]
  constructor
  · linarith
  constructor <;> nlinarith

theorem bracket_scale {c u a : ℝ} {x : Jet}
    (ha : 0 ≤ a) (hx : Bracket c u x) : Bracket c u (jscale a x) := by
  rcases hx with ⟨h0, h1, h2⟩
  dsimp [Bracket, jscale]
  refine ⟨mul_nonneg ha h0, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha]

theorem bracket_mix {c u a : ℝ} {x y : Jet}
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : Bracket c u x) (hy : Bracket c u y) : Bracket c u (jmix a x y) :=
  bracket_add (bracket_scale ha hx) (bracket_scale (sub_nonneg.mpr ha1) hy)

theorem bracket_mutation {c u v a b : ℝ} {x : Jet}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbv : b ≤ (v-u)*a)
    (hx : Bracket c u x) : Bracket c v (jmul (a,b) x) := by
  rcases hx with ⟨h0, h1, h2⟩
  dsimp [Bracket, jmul]
  refine ⟨mul_nonneg ha h0, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hb h0]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_right hbv h0]

theorem bracket_coalescence {c u a t : ℝ} {x : Jet}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hx : Bracket c u x) :
    Bracket (c+t) u (jmul (a,-t*a) x) := by
  rcases hx with ⟨h0, h1, h2⟩
  dsimp [Bracket, jmul]
  refine ⟨mul_nonneg ha h0, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_nonneg (mul_nonneg ht ha) h0]

theorem bracket_sum {ι : Type*} (s : Finset ι) {c u : ℝ} {x : ι → Jet}
    (hx : ∀ i ∈ s, Bracket c u (x i)) :
    Bracket c u (∑ i ∈ s, (x i).1, ∑ i ∈ s, (x i).2) := by
  refine ⟨sum_nonneg fun i hi => (hx i hi).1, ?_, ?_⟩
  · simpa only [mul_sum] using sum_le_sum (fun i hi => (hx i hi).2.1)
  · simpa only [mul_sum] using sum_le_sum (fun i hi => (hx i hi).2.2)

theorem slope_zero {c u : ℝ} {x : Jet} (hx : Bracket c u x) (h : x.1 = 0) :
    x.2 = 0 := by
  have := hx.2
  simp only [h, mul_zero, neg_mul] at this
  linarith [this.1, this.2]

theorem fisher_nonneg {x : Jet} (h : 0 ≤ x.1) : 0 ≤ fisher x :=
  div_nonneg (sq_nonneg _) h

theorem bracket_fisher {c u : ℝ} {x : Jet}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hx : Bracket c u x) :
    fisher x ≤ x.1 * (c^2+u^2) := by
  by_cases hp : x.1 = 0
  · simp [fisher, hp]
  have hp' : 0 < x.1 := lt_of_le_of_ne hx.1 (Ne.symm hp)
  apply (div_le_iff₀ hp').2
  by_cases hd : 0 ≤ x.2
  · have hprod := mul_nonneg (sub_nonneg.mpr hx.2.2)
      (add_nonneg (mul_nonneg hu hp'.le) hd)
    have hc2 := mul_nonneg (sq_nonneg c) (sq_nonneg x.1)
    nlinarith
  · have hneg : 0 ≤ -x.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hd))
    have hlo : -x.2 ≤ c*x.1 := by linarith [hx.2.1]
    have hprod := mul_nonneg (sub_nonneg.mpr hlo)
      (add_nonneg (mul_nonneg hc hp'.le) hneg)
    have hu2 := mul_nonneg (sq_nonneg u) (sq_nonneg x.1)
    nlinarith

theorem fisher_coarsening {ι : Type*} (s : Finset ι) (x : ι → Jet)
    (hp : ∀ i ∈ s, 0 ≤ (x i).1)
    (hz : ∀ i ∈ s, (x i).1 = 0 → (x i).2 = 0) :
    fisher (∑ i ∈ s, (x i).1, ∑ i ∈ s, (x i).2) ≤
      ∑ i ∈ s, fisher (x i) := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => fisher_nonneg (hp i hi)) hp
    (fun i hi => show (x i).2^2 ≤ fisher (x i) * (x i).1 from by
      by_cases h : (x i).1 = 0
      · simp [h, hz i hi h, fisher]
      · simp [fisher, div_mul_cancel₀ _ h])
  dsimp [fisher]
  exact div_le_of_le_mul₀ (sum_nonneg hp)
    (sum_nonneg fun i hi => fisher_nonneg (hp i hi)) (by simpa [fisher, mul_comm] using hc)

theorem active_bounds {d r : ℕ} (hr : r ≤ d+2) :
    0 ≤ active d r ∧ active d r ≤ 1 := by
  have hden : (0 : ℝ) < d+2 := by positivity
  refine ⟨by unfold active; positivity, ?_⟩
  unfold active
  apply (div_le_one hden).2
  exact_mod_cast hr

theorem both_bounds {d r : ℕ} (hr : r ≤ d+2) :
    0 ≤ both d r ∧ both d r ≤ 1 := by
  have hn : r*(r-1) ≤ (d+2)*(d+1) := by
    have hs : r-1 ≤ d+1 := by omega
    exact Nat.mul_le_mul hr hs
  unfold both
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    exact_mod_cast hn

theorem C_nonneg {θ : ℝ} (hθ : 0 < θ) (d : ℕ) : 0 ≤ C θ d := by
  unfold C
  exact sum_nonneg fun j hj => by positivity

theorem C_succ (θ : ℝ) (d : ℕ) : C θ (d+1) = C θ d + 1/(θ+(d+1)) := by
  simp [C, sum_range_succ]

theorem den_pos {θ z : ℝ} (h : admissible θ z) (j : ℕ) :
    0 < den θ z (j+1) := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have hz : z-1 < 1/θ := by linarith [h.2.2]
  have ht : (z-1)*θ < 1 := (lt_div_iff₀ h.1).1 hz
  dsimp [den]
  push_cast
  nlinarith

theorem budget_nonneg {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    0 ≤ G θ z d ∧ 0 ≤ L θ z d ∧ 0 ≤ V θ z d ∧ 0 ≤ U θ z d ∧ 0 ≤ H θ z d := by
  have hθ := h.1
  have hG : 0 ≤ G θ z d := by
    unfold G
    exact prod_nonneg fun j hj => div_nonneg (by positivity) (den_pos h j).le
  have hL : 0 ≤ L θ z d := by
    unfold L
    exact sum_nonneg fun j hj => div_nonneg (mul_nonneg h.1.le (by linarith [h.2.1]))
      (den_pos h j).le
  have hV : 0 ≤ V θ z d := by
    unfold V
    exact sum_nonneg fun j hj => by
      apply div_nonneg
      · have : 0 < z := by linarith [h.2.1]
        positivity
      · positivity
  exact ⟨hG, hL, hV, mul_nonneg hG hL, mul_nonneg hG (add_nonneg (sq_nonneg _) hV)⟩

/- Canonical module: Recurrence.lean -/
open Finset

def jetSum (N : ℕ) (x : ℕ → Jet) : Jet :=
  (∑ k ∈ range N, (x k).1, ∑ k ∈ range N, (x k).2)
def shift (x : ℕ → Jet) : ℕ → Jet
  | 0 => jzero
  | k+1 => x k

theorem jetSum_add (N : ℕ) (x y : ℕ → Jet) :
    jetSum N (fun k => jadd (x k) (y k)) = jadd (jetSum N x) (jetSum N y) := by
  ext <;> simp [jetSum, jadd, sum_add_distrib]

theorem jetSum_scale (N : ℕ) (a : ℝ) (x : ℕ → Jet) :
    jetSum N (fun k => jscale a (x k)) = jscale a (jetSum N x) := by
  ext <;> simp [jetSum, jscale, mul_sum]

theorem jetSum_mul (N : ℕ) (a : Jet) (x : ℕ → Jet) :
    jetSum N (fun k => jmul a (x k)) = jmul a (jetSum N x) := by
  ext <;> simp [jetSum, jmul, mul_sum, sum_add_distrib]

theorem jetSum_mix (N : ℕ) (a : ℝ) (x y : ℕ → Jet) :
    jetSum N (fun k => jmix a (x k) (y k)) = jmix a (jetSum N x) (jetSum N y) := by
  simp only [jmix, jetSum_add, jetSum_scale]

theorem jetSum_shift (N : ℕ) (x : ℕ → Jet) : jetSum (N+1) (shift x) = jetSum N x := by
  ext <;> simp [jetSum, sum_range_succ', shift, jzero]

theorem jetSum_zero (N : ℕ) : jetSum N (fun _ => jzero) = jzero := by
  ext <;> simp [jetSum, jzero]

theorem jmix_self (a : ℝ) (x : Jet) : jmix a x x = x := by
  ext <;> simp [jmix, jadd, jscale] <;> ring

theorem jmix_zero (x y : Jet) : jmix 0 x y = y := by
  ext <;> simp [jmix, jadd, jscale]

theorem jmix_one (x y : Jet) : jmix 1 x y = x := by
  ext <;> simp [jmix, jadd, jscale]

theorem jointF_support (θ : ℝ) (f d r s k : ℕ) (hk : r < k) :
    jointF θ f d r s k = jzero := by
  cases d with
  | zero =>
      have h : ¬ (r ≤ 1 ∧ s = 0 ∧ k = r) := by omega
      simp only [jointF, if_neg h]
  | succ d =>
      cases f with
      | zero => rfl
      | succ f =>
          have h : ¬ (r ≤ d+2 ∧ k ≤ r) := by omega
          simp only [jointF, if_neg h]

theorem jointF_invalid (θ : ℝ) (f d r s k : ℕ) (hr : d+1 < r) :
    jointF θ f d r s k = jzero := by
  cases d with
  | zero =>
      have h : ¬ (r ≤ 1 ∧ s = 0 ∧ k = r) := by omega
      simp only [jointF, if_neg h]
  | succ d =>
      cases f with
      | zero => rfl
      | succ f =>
          have h : ¬ (r ≤ d+2 ∧ k ≤ r) := by omega
          simp only [jointF, if_neg h]

theorem jetSum_extend (x : ℕ → Jet) (r R : ℕ) (hr : r ≤ R)
    (hx : ∀ k, r < k → x k = jzero) : jetSum (R+1) x = jetSum (r+1) x := by
  have hsub : range (r+1) ⊆ range (R+1) := range_mono (by omega)
  apply Prod.ext
  all_goals
    dsimp [jetSum]
    symm
    apply sum_subset hsub
    intro k hk hkr
    have hlt : r < k := by simp only [mem_range] at hk hkr; omega
    simp [hx k hlt, jzero]

theorem both_full (d : ℕ) : both d (d+2) = 1 := by
  have hne : ((((d+2)*(d+1) : ℕ) : ℝ)) ≠ 0 := by positivity
  have hs : d+2-1 = d+1 := by omega
  unfold both
  rw [hs, div_self hne]

/-- Summing all allele counts removes the subsample state exactly. -/
theorem jointF_marginal (θ : ℝ) (f d r s : ℕ) (hr : r ≤ d+1) :
    jetSum (r+1) (jointF θ f d r s) = siteF θ f d s := by
  induction f generalizing d r s with
  | zero =>
      cases d with
      | zero =>
          by_cases hs : s = 0
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
      | succ d => simp [jetSum, jointF, siteF, jzero]
  | succ f ih =>
      cases d with
      | zero =>
          by_cases hs : s = 0
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
      | succ d =>
          have hfirst : jetSum (r+1) (jointF θ f d (r-1) s) = siteF θ f d s := by
            rw [jetSum_extend _ (r-1) r (by omega)
              (fun k hk => jointF_support _ _ _ _ _ _ hk)]
            exact ih d (r-1) s (by omega)
          have hcoal :
              jetSum (r+1) (fun k => jmix (both d r)
                (jointF θ f d (r-1) s k) (jointF θ f d r s k)) = siteF θ f d s := by
            rw [jetSum_mix, hfirst]
            by_cases hvalid : r ≤ d+1
            · rw [ih d r s hvalid, jmix_self]
            · have heq : r = d+2 := by omega
              subst r
              rw [both_full, jmix_one]
          have hsum : jetSum (r+1) (jointF θ (f+1) (d+1) r s) =
              jadd (jmul (coalescence θ (d+1)) (siteF θ f d s))
                (match s with
                | 0 => jzero
                | s+1 => jmul (mutation θ (d+1))
                    (jetSum (r+1) (fun k => jmix (active d r)
                      (shift (jointF θ f (d+1) (r-1) s) k)
                      (jointF θ f (d+1) r s k)))) := by
            let A : ℕ → Jet := fun k => jmul (coalescence θ (d+1))
              (jmix (both d r) (jointF θ f d (r-1) s k) (jointF θ f d r s k))
            let B : ℕ → Jet := fun k => match s with
              | 0 => jzero
              | s+1 => jmul (mutation θ (d+1))
                  (jmix (active d r) (shift (jointF θ f (d+1) (r-1) s) k)
                    (jointF θ f (d+1) r s k))
            have hpoint : ∀ k ∈ range (r+1),
                jointF θ (f+1) (d+1) r s k = jadd (A k) (B k) := by
              intro k hk
              have hkr : k ≤ r := by simp only [mem_range] at hk; omega
              have hv : r ≤ d+2 ∧ k ≤ r := ⟨hr, hkr⟩
              cases s <;> cases k <;> simp only [jointF, if_pos hv, A, B, shift]
            have he : jetSum (r+1) (jointF θ (f+1) (d+1) r s) =
                jetSum (r+1) (fun k => jadd (A k) (B k)) := by
              apply Prod.ext <;> dsimp only [jetSum] <;> apply sum_congr rfl <;> intro k hk
              · exact congrArg Prod.fst (hpoint k hk)
              · exact congrArg Prod.snd (hpoint k hk)
            rw [he, jetSum_add]
            change jadd (jetSum (r+1) (fun k => jmul (coalescence θ (d+1))
              (jmix (both d r) (jointF θ f d (r-1) s k) (jointF θ f d r s k))))
              (jetSum (r+1) B) = _
            rw [jetSum_mul, hcoal]
            cases s with
            | zero => simp only [B, jetSum_zero]
            | succ s => simp only [B, jetSum_mul]
          rw [hsum]
          cases s with
          | zero => rfl
          | succ s =>
              dsimp only
              rw [jetSum_mix, ih (d+1) r s hr]
              by_cases hr0 : r = 0
              · subst r
                simp [active, jmix_zero, siteF]
              · rw [jetSum_shift]
                have hs : r-1+1 = r := by omega
                have hshift : jetSum r (jointF θ f (d+1) (r-1) s) = siteF θ f (d+1) s := by
                  simpa only [hs] using ih (d+1) (r-1) s (by omega)
                rw [hshift, jmix_self]
                rfl

theorem jointF_bracket {θ : ℝ} (hθ : 0 < θ) (f d r s k : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (jointF θ f d r s k) := by
  induction f generalizing d r s k with
  | zero =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs with h
          · rcases h with ⟨_, rfl, _⟩; simp [Bracket, jone, C]
          · exact bracket_zero _ _
      | succ d => exact bracket_zero _ _
  | succ f ih =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs with h
          · rcases h with ⟨_, rfl, _⟩; simp [Bracket, jone, C]
          · exact bracket_zero _ _
      | succ d =>
          by_cases hvalid : r ≤ d+2 ∧ k ≤ r
          · have hc := bracket_mix (both_bounds hvalid.1).1 (both_bounds hvalid.1).2
                (ih d (r-1) s k) (ih d r s k)
            have hden : 0 < θ+(d+1) := by positivity
            have hcoal : Bracket (C θ (d+1)) ((s : ℝ)/θ)
                (jmul (coalescence θ (d+1))
                  (jmix (both d r) (jointF θ f d (r-1) s k)
                    (jointF θ f d r s k))) := by
              rw [C_succ]
              have hb : coalescence θ (d+1) =
                  (((d+1 : ℕ) : ℝ)/(θ+(d+1)),
                    -(1/(θ+(d+1))) * (((d+1 : ℕ) : ℝ)/(θ+(d+1)))) := by
                ext <;> dsimp [coalescence] <;> push_cast <;> field_simp <;> ring
              rw [hb]
              exact bracket_coalescence (by positivity) (by positivity) hc
            cases s with
            | zero =>
                simpa only [jointF, if_pos hvalid] using
                  bracket_add hcoal (bracket_zero (C θ (d+1)) (0/θ))
            | succ s =>
                have hleft : Bracket (C θ (d+1)) ((s : ℝ)/θ)
                    (match k with | 0 => jzero | k+1 => jointF θ f (d+1) (r-1) s k) := by
                  cases k
                  · exact bracket_zero _ _
                  · exact ih _ _ _ _
                have hm := bracket_mix (active_bounds hvalid.1).1 (active_bounds hvalid.1).2
                  hleft (ih (d+1) r s k)
                have hb : ((d+1 : ℕ) : ℝ)/(θ+(d+1))^2 ≤
                    (((s+1 : ℕ) : ℝ)/θ - (s : ℝ)/θ) * (θ/(θ+(d+1))) := by
                  have he : (((s+1 : ℕ) : ℝ)/θ - (s : ℝ)/θ) *
                      (θ/(θ+(d+1))) = 1/(θ+(d+1)) := by
                    push_cast
                    field_simp [ne_of_gt hθ, ne_of_gt hden]
                    ring
                  rw [he]
                  apply (div_le_div_iff₀ (sq_pos_of_pos hden) hden).2
                  push_cast
                  nlinarith [mul_pos hθ hden]
                have hm' := bracket_mutation (by positivity : 0 ≤ θ/(θ+(d+1)))
                  (by positivity : 0 ≤ ((d+1 : ℕ) : ℝ)/(θ+(d+1))^2) hb hm
                have hh := bracket_add hcoal hm'
                cases k <;> simpa only [jointF, if_pos hvalid, mutation, Nat.cast_add, Nat.cast_one] using! hh
          · simp only [jointF, if_neg hvalid]
            exact bracket_zero _ _

theorem siteF_bracket {θ : ℝ} (hθ : 0 < θ) (f d s : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (siteF θ f d s) := by
  have hs := bracket_sum (range (0+1))
    (fun k hk => jointF_bracket hθ f d 0 s k)
  simpa only [← jointF_marginal θ f d 0 s (by omega), jetSum] using hs

theorem jointF_stable (θ : ℝ) (f g d r s k : ℕ)
    (hf : d+s ≤ f) (hg : d+s ≤ g) :
    jointF θ f d r s k = jointF θ g d r s k := by
  induction f generalizing g d r s k with
  | zero =>
      have hd : d = 0 := by omega
      subst d
      simp only [jointF]
  | succ f ih =>
      cases d with
      | zero => simp only [jointF]
      | succ d =>
          cases g with
          | zero => omega
          | succ g =>
              by_cases hv : r ≤ d+2 ∧ k ≤ r
              · cases s with
                | zero =>
                    simp only [jointF, if_pos hv]
                    rw [ih g d (r-1) 0 k (by omega) (by omega),
                      ih g d r 0 k (by omega) (by omega)]
                | succ s =>
                    simp only [jointF, if_pos hv]
                    rw [ih g d (r-1) (s+1) k (by omega) (by omega),
                      ih g d r (s+1) k (by omega) (by omega),
                      ih g (d+1) r s k (by omega) (by omega)]
                    cases k
                    · rfl
                    · dsimp only
                      rw [ih g (d+1) (r-1) s _ (by omega) (by omega)]
              · simp only [jointF, if_neg hv]

theorem siteF_stable (θ : ℝ) (f g d s : ℕ)
    (hf : d+s ≤ f) (hg : d+s ≤ g) : siteF θ f d s = siteF θ g d s := by
  rw [← jointF_marginal θ f d 0 s (by omega),
    ← jointF_marginal θ g d 0 s (by omega)]
  apply Prod.ext <;> dsimp only [jetSum] <;> apply sum_congr rfl <;> intro k hk
  · exact congrArg Prod.fst (jointF_stable θ f g d 0 s k hf hg)
  · exact congrArg Prod.snd (jointF_stable θ f g d 0 s k hf hg)

theorem joint_marginal (θ : ℝ) (d s : ℕ) :
    jetSum (d+2) (joint θ d s) = sites θ d s := by
  exact jointF_marginal θ (d+s) d (d+1) s (by omega)

theorem joint_bracket {θ : ℝ} (hθ : 0 < θ) (d s k : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (joint θ d s k) :=
  jointF_bracket hθ _ _ _ _ _

theorem sites_bracket {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (sites θ d s) :=
  siteF_bracket hθ _ _ _

/- Canonical module: Calculus.lean -/
def IsJet (x : ℝ → Jet) (θ : ℝ) : Prop := HasDerivAt (fun t => (x t).1) (x θ).2 θ

theorem isJet_zero (θ : ℝ) : IsJet (fun _ => jzero) θ := by
  exact hasDerivAt_const θ 0

theorem isJet_one (θ : ℝ) : IsJet (fun _ => jone) θ := by
  exact hasDerivAt_const θ 1

theorem isJet_add {x y : ℝ → Jet} {θ : ℝ} (hx : IsJet x θ) (hy : IsJet y θ) :
    IsJet (fun t => jadd (x t) (y t)) θ := hx.add hy

theorem isJet_scale {x : ℝ → Jet} {θ : ℝ} (a : ℝ) (hx : IsJet x θ) :
    IsJet (fun t => jscale a (x t)) θ := hx.const_mul a

theorem isJet_mul {x y : ℝ → Jet} {θ : ℝ} (hx : IsJet x θ) (hy : IsJet y θ) :
    IsJet (fun t => jmul (x t) (y t)) θ := by
  simpa only [IsJet, jmul] using! hx.mul hy

theorem isJet_mix {x y : ℝ → Jet} {θ : ℝ} (a : ℝ)
    (hx : IsJet x θ) (hy : IsJet y θ) : IsJet (fun t => jmix a (x t) (y t)) θ :=
  isJet_add (isJet_scale a hx) (isJet_scale (1-a) hy)

theorem isJet_mutation {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    IsJet (fun t => mutation t j) θ := by
  have hn : θ+(j : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have ht := (hasDerivAt_id θ).div ((hasDerivAt_id θ).add_const (j : ℝ)) hn
  unfold IsJet mutation
  convert ht using 1 <;> first | rfl | (simp only [id_eq]; ring)

theorem isJet_coalescence {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    IsJet (fun t => coalescence t j) θ := by
  have hn : θ+(j : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have ht := (hasDerivAt_const θ (j : ℝ)).div ((hasDerivAt_id θ).add_const (j : ℝ)) hn
  unfold IsJet coalescence
  convert ht using 1 <;> first | rfl | (simp only [id_eq]; ring)

theorem jointF_isJet {θ : ℝ} (hθ : 0 < θ) (f d r s k : ℕ) :
    IsJet (fun t => jointF t f d r s k) θ := by
  induction f generalizing d r s k with
  | zero =>
      cases d with
      | zero =>
          by_cases h : r ≤ 1 ∧ s = 0 ∧ k = r
          · simpa only [jointF, if_pos h] using isJet_one θ
          · simpa only [jointF, if_neg h] using isJet_zero θ
      | succ d => exact isJet_zero θ
  | succ f ih =>
      cases d with
      | zero =>
          by_cases h : r ≤ 1 ∧ s = 0 ∧ k = r
          · simpa only [jointF, if_pos h] using isJet_one θ
          · simpa only [jointF, if_neg h] using isJet_zero θ
      | succ d =>
          by_cases h : r ≤ d+2 ∧ k ≤ r
          · have hc := isJet_mul (isJet_coalescence hθ (d+1))
                (isJet_mix (both d r) (ih d (r-1) s k) (ih d r s k))
            cases s with
            | zero => simpa only [jointF, if_pos h] using isJet_add hc (isJet_zero θ)
            | succ s =>
                cases k with
                | zero =>
                    have hm := isJet_mul (isJet_mutation hθ (d+1))
                      (isJet_mix (active d r) (isJet_zero θ) (ih (d+1) r s 0))
                    simpa only [jointF, if_pos h] using isJet_add hc hm
                | succ k =>
                    have hm := isJet_mul (isJet_mutation hθ (d+1))
                      (isJet_mix (active d r) (ih (d+1) (r-1) s k) (ih (d+1) r s (k+1)))
                    simpa only [jointF, if_pos h] using isJet_add hc hm
          · simpa only [jointF, if_neg h] using isJet_zero θ

theorem joint_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (d s k : ℕ) :
    HasDerivAt (fun t => (joint t d s k).1) (joint θ d s k).2 θ :=
  jointF_isJet hθ _ _ _ _ _

theorem sites_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    HasDerivAt (fun t => (sites t d s).1) (sites θ d s).2 θ := by
  have he : (fun t => sites t d s) = fun t => jointF t (d+s) d 0 s 0 := by
    funext t
    symm
    simpa only [jetSum, Nat.zero_add, Finset.sum_range_one, Prod.eta] using!
      jointF_marginal t (d+s) d 0 s (by omega)
  change IsJet (fun t => sites t d s) θ
  rw [he]
  exact jointF_isJet hθ _ _ _ _ _

/- Canonical module: Moments.lean -/
open Finset

/-- The three finite generating-function budgets are exact fixed points of
the first-event recurrences. No infinite-series evaluation is assumed. -/
theorem budget_fixedpoint {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    G θ z (d+1) = (coalescence θ (d+1)).1 * G θ z d +
      (mutation θ (d+1)).1 * z * G θ z (d+1) ∧
    U θ z (d+1) = (coalescence θ (d+1)).1 * U θ z d +
      (mutation θ (d+1)).1 * z * (U θ z (d+1) + G θ z (d+1)) ∧
    H θ z (d+1) = (coalescence θ (d+1)).1 * H θ z d +
      (mutation θ (d+1)).1 * z *
        (H θ z (d+1) + 2*U θ z (d+1) + G θ z (d+1)) := by
  have hθ := h.1
  have hD := ne_of_gt (den_pos h d)
  have hT : θ+(d+1) ≠ 0 := ne_of_gt (by positivity : 0 < θ+(d+1))
  constructor
  · simp only [G, prod_range_succ, mutation, coalescence]
    dsimp [den] at *
    push_cast at *
    field_simp
    ring
  constructor
  · simp only [U, G, L, prod_range_succ, sum_range_succ, mutation, coalescence]
    dsimp [den] at *
    push_cast at *
    field_simp
    ring
  · simp only [H, U, G, L, V, prod_range_succ, sum_range_succ, mutation, coalescence]
    dsimp [den] at *
    push_cast at *
    field_simp
    ring

theorem prefMoment_terminal (θ z : ℝ) (f M : ℕ) :
    prefMoment θ z f 0 M 0 = 1 ∧ prefMoment θ z f 0 M 1 = 0 ∧
      prefMoment θ z f 0 M 2 = 0 := by
  simp [prefMoment, siteF, jone, jzero, apply_ite Prod.fst, mul_ite]

theorem prefMoment_nofuel (θ z : ℝ) (d M p : ℕ) :
    prefMoment θ z 0 (d+1) M p = 0 := by
  simp [prefMoment, siteF, jzero]

theorem prefMoment_at_zero (θ z : ℝ) (f d : ℕ) :
    prefMoment θ z (f+1) (d+1) 0 0 =
      (coalescence θ (d+1)).1 * prefMoment θ z f d 0 0 ∧
    prefMoment θ z (f+1) (d+1) 0 1 = 0 ∧
    prefMoment θ z (f+1) (d+1) 0 2 = 0 := by
  simp [prefMoment, siteF, jadd, jmul, jzero]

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
  have step (p : ℕ) :
      prefMoment θ z (f+1) (d+1) (M+1) p =
        (coalescence θ (d+1)).1 * prefMoment θ z f d (M+1) p +
          (mutation θ (d+1)).1*z *
            ∑ s ∈ range (M+1), ((s : ℝ)+1)^p * z^s * (siteF θ f (d+1) s).1 := by
    unfold prefMoment
    rw [sum_range_succ' _ (M+1), sum_range_succ' _ (M+1)]
    rw [mul_add, add_right_comm (_ * _) (_ * _) (_ * _)]
    apply congrArg₂ (· + ·)
    · rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      simp only [siteF, jadd, jmul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    · simp only [siteF, jadd, jmul, jzero]
      ring
  constructor
  · simpa only [prefMoment, pow_zero] using step 0
  constructor
  · rw [step]
    unfold prefMoment
    rw [← sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro s hs
    ring
  · rw [step]
    unfold prefMoment
    rw [mul_sum _ _ 2, ← sum_add_distrib, ← sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro s hs
    ring

/-- Exact geometric-product moment majorants for every finite event budget. -/
theorem finite_moment_bounds {θ z : ℝ} (h : admissible θ z) (f d M : ℕ) :
    prefMoment θ z f d M 0 ≤ G θ z d ∧
    prefMoment θ z f d M 1 ≤ U θ z d ∧
    prefMoment θ z f d M 2 ≤ H θ z d := by
  induction f generalizing d M with
  | zero =>
      cases d with
      | zero =>
          rcases prefMoment_terminal θ z 0 M with ⟨h0,h1,h2⟩
          rw [h0,h1,h2]
          simp [G,U,H,L,V]
      | succ d =>
          simp only [prefMoment_nofuel]
          exact ⟨(budget_nonneg h _).1, (budget_nonneg h _).2.2.2.1,
            (budget_nonneg h _).2.2.2.2⟩
  | succ f ih =>
      cases d with
      | zero =>
          rcases prefMoment_terminal θ z (f+1) M with ⟨h0,h1,h2⟩
          rw [h0,h1,h2]
          simp [G,U,H,L,V]
      | succ d =>
          have hθ := h.1
          have hz : 0 < z := by linarith [h.2.1]
          have hb : 0 ≤ (coalescence θ (d+1)).1 := by
            dsimp [coalescence]; positivity
          have ha : 0 ≤ (mutation θ (d+1)).1*z := by
            dsimp [mutation]; positivity
          have hg := (budget_nonneg h (d+1)).1
          have hu := (budget_nonneg h (d+1)).2.2.2.1
          have hh := (budget_nonneg h (d+1)).2.2.2.2
          rcases budget_fixedpoint h d with ⟨eq0, eq1, eq2⟩
          cases M with
          | zero =>
              rcases prefMoment_at_zero θ z f d with ⟨h0,h1,h2⟩
              rw [h0,h1,h2]
              refine ⟨?_,hu,hh⟩
              have hi := mul_le_mul_of_nonneg_left (ih d 0).1 hb
              have hpos := mul_nonneg ha hg
              nlinarith
          | succ M =>
              rcases prefMoment_step θ z f d M with ⟨h0,h1,h2⟩
              rcases ih d (M+1) with ⟨i0,i1,i2⟩
              rcases ih (d+1) M with ⟨j0,j1,j2⟩
              rw [h0,h1,h2]
              refine ⟨?_,?_,?_⟩
              · nlinarith [mul_le_mul_of_nonneg_left i0 hb,
                  mul_le_mul_of_nonneg_left j0 ha]
              · have hj : prefMoment θ z f (d+1) M 1 + prefMoment θ z f (d+1) M 0 ≤
                    U θ z (d+1)+G θ z (d+1) := by linarith
                nlinarith [mul_le_mul_of_nonneg_left i1 hb,
                  mul_le_mul_of_nonneg_left hj ha]
              · have hj : prefMoment θ z f (d+1) M 2 + 2*prefMoment θ z f (d+1) M 1 +
                    prefMoment θ z f (d+1) M 0 ≤
                    H θ z (d+1)+2*U θ z (d+1)+G θ z (d+1) := by linarith
                nlinarith [mul_le_mul_of_nonneg_left i2 hb,
                  mul_le_mul_of_nonneg_left hj ha]

theorem moment_eq_fuel (θ z : ℝ) (d M p : ℕ) :
    moment θ z d M p = prefMoment θ z (d+M) d M p := by
  apply sum_congr rfl
  intro s hs
  have hsM : s ≤ M := by simp only [mem_range] at hs; omega
  rw [show sites θ d s = siteF θ (d+M) d s from
    siteF_stable θ (d+s) (d+M) d s (by omega) (by omega)]

theorem moment_bounds {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    moment θ z d M 0 ≤ G θ z d ∧
    moment θ z d M 1 ≤ U θ z d ∧
    moment θ z d M 2 ≤ H θ z d := by
  simpa only [moment_eq_fuel] using finite_moment_bounds h (d+M) d M

theorem envelope_nonneg {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ envelope θ d s := by
  unfold envelope
  apply mul_nonneg (sites_bracket hθ d s).1
  positivity

theorem weighted_envelope_bound {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    (∑ s ∈ range (M+1), z^s * envelope θ d s) ≤ tailConstant θ z d := by
  have he : (∑ s ∈ range (M+1), z^s * envelope θ d s) =
      (C θ d)^2 * moment θ z d M 0 + moment θ z d M 2 / θ^2 := by
    simp only [moment, envelope, pow_zero, one_mul, sum_div, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    ring
  rw [he]
  have hm := moment_bounds h d M
  have h0 := mul_le_mul_of_nonneg_left hm.1 (sq_nonneg (C θ d))
  have h2 := div_le_div_of_nonneg_right hm.2.2 (sq_nonneg θ)
  dsimp [tailConstant, H] at h2 ⊢
  exact (add_le_add h0 h2).trans_eq (by ring)

theorem tail_envelope_bound {θ z : ℝ} (h : admissible θ z) (d M N : ℕ) :
    (∑ s ∈ (range (N+1)).filter (fun s => M < s), envelope θ d s) ≤
      errorBound θ z d M := by
  have hz : 0 < z := by linarith [h.2.1]
  have hp : 0 < z^(M+1) := pow_pos hz _
  have hterm : ∀ s ∈ (range (N+1)).filter (fun s => M < s),
      envelope θ d s ≤ (z^s * envelope θ d s) / z^(M+1) := by
    intro s hs
    have hs' : M+1 ≤ s := by have := (mem_filter.mp hs).2; omega
    have hpow := pow_le_pow_right₀ h.2.1.le hs'
    apply (le_div_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_right hpow (envelope_nonneg h.1 d s)]
  calc
    _ ≤ ∑ s ∈ (range (N+1)).filter (fun s => M < s),
          (z^s*envelope θ d s)/z^(M+1) := sum_le_sum hterm
    _ = (∑ s ∈ (range (N+1)).filter (fun s => M < s), z^s*envelope θ d s)/z^(M+1) :=
      (sum_div _ _ _).symm
    _ ≤ (∑ s ∈ range (N+1), z^s*envelope θ d s)/z^(M+1) := by
      apply div_le_div_of_nonneg_right _ hp.le
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs hnot
      exact mul_nonneg (pow_nonneg hz.le _) (envelope_nonneg h.1 d s)
    _ ≤ tailConstant θ z d / z^(M+1) :=
      div_le_div_of_nonneg_right (weighted_envelope_bound h d N) hp.le
    _ = errorBound θ z d M := rfl

/- Canonical module: Main.lean -/
open Finset Filter Topology

theorem row_information_bounds {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ siteRow θ d s ∧ siteRow θ d s ≤ jointRow θ d s ∧
      jointRow θ d s ≤ envelope θ d s := by
  have hc := C_nonneg hθ d
  have hu : 0 ≤ (s : ℝ)/θ := by positivity
  have hm := joint_marginal θ d s
  refine ⟨fisher_nonneg (sites_bracket hθ d s).1, ?_, ?_⟩
  · have hcon := fisher_coarsening (range (d+2)) (joint θ d s)
      (fun k hk => (joint_bracket hθ d s k).1)
      (fun k hk hp => slope_zero (joint_bracket hθ d s k) hp)
    simpa only [← hm, jetSum, jointRow, siteRow] using hcon
  · have hsum := sum_le_sum (fun k (hk : k ∈ range (d+2)) =>
      bracket_fisher hc hu (joint_bracket hθ d s k))
    have hp := congrArg Prod.fst hm
    dsimp [jetSum] at hp
    simpa only [jointRow, ← sum_mul, hp, envelope, div_pow] using hsum

theorem gain_row_bounds {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    0 ≤ gainRow θ d s ∧ gainRow θ d s ≤ envelope θ d s := by
  rcases row_information_bounds hθ d s with ⟨h0,h1,h2⟩
  dsimp [gainRow]
  constructor <;> linarith

theorem error_nonneg {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    0 ≤ errorBound θ z d M := by
  have hG := (budget_nonneg h d).1
  have hV := (budget_nonneg h d).2.2.1
  have hz : 0 < z := by linarith [h.2.1]
  dsimp [errorBound, tailConstant]
  positivity

theorem partialInfo_mono {a : ℕ → ℝ} (ha : ∀ s, 0 ≤ a s) :
    Monotone (partialInfo a) := by
  intro M N hMN
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro s hs hnot
  exact ha s

theorem finite_certificate {θ z : ℝ} (h : admissible θ z) (d M N : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    partialInfo a N ≤ partialInfo a M + errorBound θ z d M := by
  by_cases hNM : N ≤ M
  · have hm := partialInfo_mono ha hNM
    linarith [error_nonneg h d M]
  have hMN : M+1 ≤ N+1 := by omega
  have heq : (range (N+1)).filter (fun s => M < s) = Ico (M+1) (N+1) := by
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have ht := tail_envelope_bound h d M N
  rw [heq] at ht
  have hsum : (∑ s ∈ Ico (M+1) (N+1), a s) ≤
      ∑ s ∈ Ico (M+1) (N+1), envelope θ d s :=
    sum_le_sum (fun s hs => hb s)
  have hid := sum_range_add_sum_Ico a hMN
  dsimp [partialInfo]
  linarith

/-- Main finite-to-infinite certificate. The envelope was proved from the
actual count recurrence in `Recurrence` and `Moments`, not assumed. -/
theorem information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    partialInfo a M ≤ fullInfo a ∧
      fullInfo a ≤ partialInfo a M + errorBound θ z d M := by
  have hne : (Set.range (partialInfo a)).Nonempty := ⟨_, ⟨0,rfl⟩⟩
  have hbounded : BddAbove (Set.range (partialInfo a)) := by
    refine ⟨partialInfo a 0 + errorBound θ z d 0, ?_⟩
    rintro x ⟨N,rfl⟩
    exact finite_certificate h d 0 N a ha hb
  constructor
  · exact le_csSup hbounded ⟨M,rfl⟩
  · apply csSup_le hne
    rintro x ⟨N,rfl⟩
    exact finite_certificate h d M N a ha hb

theorem error_tends_to_zero {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    Tendsto (fun M => errorBound θ z d M) atTop (𝓝 0) := by
  have hz : 0 < z := by linarith [h.2.1]
  have hr0 : 0 ≤ 1/z := by positivity
  have hr1 : 1/z < 1 := (div_lt_one hz).2 h.2.1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
    (tailConstant θ z d / z)
  simpa only [errorBound, pow_succ, div_eq_mul_inv, mul_inv, inv_pow,
    one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm, mul_zero] using ht

theorem partialInfo_tendsto {θ z : ℝ} (h : admissible θ z) (d : ℕ)
    (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, a s ≤ envelope θ d s) :
    Tendsto (partialInfo a) atTop (𝓝 (fullInfo a)) := by
  have hlo : Tendsto (fun M => fullInfo a - errorBound θ z d M) atTop (𝓝 (fullInfo a)) := by
    simpa using tendsto_const_nhds.sub (error_tends_to_zero h d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro M; linarith [(information_interval h d M a ha hb).2]
  · intro M; exact (information_interval h d M a ha hb).1

theorem joint_information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (jointRow θ d) M ≤ fullInfo (jointRow θ d) ∧
    fullInfo (jointRow θ d) ≤ partialInfo (jointRow θ d) M + errorBound θ z d M := by
  apply information_interval h d M
  · intro s
    have hr := row_information_bounds h.1 d s
    linarith [hr.1,hr.2.1]
  · intro s; exact (row_information_bounds h.1 d s).2.2

theorem site_information_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (siteRow θ d) M ≤ fullInfo (siteRow θ d) ∧
    fullInfo (siteRow θ d) ≤ partialInfo (siteRow θ d) M + errorBound θ z d M := by
  apply information_interval h d M
  · intro s; exact (row_information_bounds h.1 d s).1
  · intro s
    exact (row_information_bounds h.1 d s).2.1.trans (row_information_bounds h.1 d s).2.2

theorem gain_identity {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    fullInfo (gainRow θ d) = fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  have hj0 : ∀ s, 0 ≤ jointRow θ d s := fun s =>
    (row_information_bounds h.1 d s).1.trans (row_information_bounds h.1 d s).2.1
  have hjb : ∀ s, jointRow θ d s ≤ envelope θ d s := fun s =>
    (row_information_bounds h.1 d s).2.2
  have hs0 : ∀ s, 0 ≤ siteRow θ d s := fun s => (row_information_bounds h.1 d s).1
  have hsb : ∀ s, siteRow θ d s ≤ envelope θ d s := fun s =>
    (row_information_bounds h.1 d s).2.1.trans (hjb s)
  have hj := partialInfo_tendsto h d (jointRow θ d) hj0 hjb
  have hs := partialInfo_tendsto h d (siteRow θ d) hs0 hsb
  have hg := partialInfo_tendsto h d (gainRow θ d)
    (fun s => (gain_row_bounds h.1 d s).1) (fun s => (gain_row_bounds h.1 d s).2)
  have heq : partialInfo (gainRow θ d) =
      fun M => partialInfo (jointRow θ d) M - partialInfo (siteRow θ d) M := by
    funext M
    simp only [partialInfo, gainRow, sum_sub_distrib]
  rw [heq] at hg
  exact tendsto_nhds_unique hg (hj.sub hs)

/-- Certified extra expected Fisher information from retaining allele count. -/
theorem certified_gain {θ z : ℝ} (h : admissible θ z) (d M : ℕ) :
    partialInfo (gainRow θ d) M ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) ∧
    fullInfo (jointRow θ d) - fullInfo (siteRow θ d) ≤
      partialInfo (gainRow θ d) M + errorBound θ z d M := by
  rw [← gain_identity h d]
  exact information_interval h d M (gainRow θ d)
    (fun s => (gain_row_bounds h.1 d s).1) (fun s => (gain_row_bounds h.1 d s).2)

theorem baseline_interval {θ z : ℝ} (h : admissible θ z) (d M : ℕ) (b : ℝ) :
    partialInfo (jointRow θ d) M - b ≤ fullInfo (jointRow θ d) - b ∧
    fullInfo (jointRow θ d) - b ≤
      partialInfo (jointRow θ d) M + errorBound θ z d M - b := by
  have hi := joint_information_interval h d M
  constructor <;> linarith [hi.1,hi.2]

def threeLower (θ : ℝ) : ℝ :=
  4*θ^2*(3*θ+4)^2 /
    ((θ+1)^4*(θ+2)*(3*θ^2+9*θ+7)*(5*θ^2+17*θ+15)*(2*θ+3))

theorem three_row_formula {θ : ℝ} (hθ : 0 < θ) :
    gainRow θ 2 2 = threeLower θ := by
  have h1 : θ+1 ≠ 0 := ne_of_gt (by positivity)
  have h2 : θ+2 ≠ 0 := ne_of_gt (by positivity)
  have h3 : 3*θ^2+9*θ+7 ≠ 0 := ne_of_gt (by positivity)
  have h4 : 5*θ^2+17*θ+15 ≠ 0 := ne_of_gt (by positivity)
  have h5 : 2*θ+3 ≠ 0 := ne_of_gt (by positivity)
  norm_num [gainRow, jointRow, siteRow, joint, sites, jointF, siteF, fisher,
    mutation, coalescence, active, both, jadd, jmul, jmix, jscale, jone, jzero,
    threeLower, sum_range_succ]
  field_simp [ne_of_gt hθ, h1, h2, h3, h4, h5]
  ring

theorem three_strict_gain {θ z : ℝ} (h : admissible θ z) :
    0 < threeLower θ ∧ threeLower θ ≤
      fullInfo (jointRow θ 2) - fullInfo (siteRow θ 2) := by
  have hθ := h.1
  constructor
  · unfold threeLower; positivity
  · have hsum : gainRow θ 2 2 ≤ partialInfo (gainRow θ 2) 2 := by
      exact single_le_sum (fun s hs => (gain_row_bounds h.1 2 s).1) (by simp)
    rw [three_row_formula h.1] at hsum
    exact hsum.trans (certified_gain h 2 2).1

theorem default_tilt_admissible {θ : ℝ} (hθ : 0 < θ) :
    admissible θ (1+1/(2*θ)) := by
  have htwo : 0 < 2*θ := by positivity
  have hinv : 1/(2*θ) < 1/θ := one_div_lt_one_div_of_lt hθ (by linarith)
  refine ⟨hθ, ?_, ?_⟩
  · linarith [one_div_pos.mpr htwo]
  · linarith

theorem exists_precision {θ z : ℝ} (h : admissible θ z) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ M, errorBound θ z d M < ε := by
  have he : ∀ᶠ M in atTop, errorBound θ z d M < ε :=
    (error_tends_to_zero h d).eventually (gt_mem_nhds hε)
  exact he.exists

def layerStates (n : ℕ) : ℕ := ∑ i ∈ range (n+1), ∑ r ∈ range (i+1), (r+1)

theorem layer_state_bound (n : ℕ) : layerStates n ≤ (n+1)^3 := by
  unfold layerStates
  calc
    _ ≤ ∑ i ∈ range (n+1), (n+1)^2 := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ n := by simp only [mem_range] at hi; omega
      calc
        (∑ r ∈ range (i+1), (r+1)) ≤ ∑ r ∈ range (i+1), (n+1) := by
          apply sum_le_sum
          intro r hr
          have hr' : r ≤ i := by simp only [mem_range] at hr; omega
          omega
        _ = (i+1)*(n+1) := by simp
        _ ≤ (n+1)^2 := by nlinarith
    _ = (n+1)^3 := by simp; ring

theorem table_state_bound (n M : ℕ) :
    (M+1)*layerStates n ≤ (M+1)*(n+1)^3 :=
  Nat.mul_le_mul_left (M+1) (layer_state_bound n)



def residual (x : Jet) (u : ℝ) : ℝ := (x.2 - u*x.1)^2 / x.1

theorem residual_eq {c b : ℝ} {x : Jet} (h : Bracket c b x) (u : ℝ) :
    residual x u = fisher x - 2*u*x.2 + u^2*x.1 := by
  by_cases hx : x.1 = 0
  · simp [residual, fisher, hx, slope_zero h hx]
  unfold residual fisher
  field_simp
  ring

theorem gain_decomposition {θ : ℝ} (hθ : 0 < θ) (d s : ℕ)
    (hq : 0 < (sites θ d s).1) :
    gainRow θ d s =
      ∑ k ∈ range (d+2), residual (joint θ d s k) ((sites θ d s).2 / (sites θ d s).1) := by
  have hp := congrArg Prod.fst (joint_marginal θ d s)
  have hd := congrArg Prod.snd (joint_marginal θ d s)
  dsimp [jetSum] at hp hd
  simp_rw [fun k => residual_eq (joint_bracket hθ d s k)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hd,hp]
  unfold gainRow jointRow siteRow fisher
  field_simp
  ring

theorem gain_witness {θ z : ℝ} (h : admissible θ z) (d s k : ℕ)
    (hk : k < d+2) (hq : 0 < (sites θ d s).1) (v : ℝ)
    (hv : 0 < v)
    (hd : v * (sites θ d s).1 ≤
      (joint θ d s k).2 - (sites θ d s).2 / (sites θ d s).1 * (joint θ d s k).1) :
    0 < (sites θ d s).1 * v^2 ∧
    (sites θ d s).1 * v^2 ≤ fullInfo (jointRow θ d) - fullInfo (siteRow θ d) := by
  have hj := joint_bracket h.1 d s k
  have hp : 0 < (joint θ d s k).1 := by
    rcases hj.1.eq_or_lt with he | he
    · have hz := slope_zero hj he.symm
      rw [hz,← he,mul_zero,sub_zero] at hd
      exact False.elim ((not_lt.mpr hd) (mul_pos hv hq))
    exact he
  have hm := congrArg Prod.fst (joint_marginal θ d s)
  dsimp [jetSum] at hm
  have hle : (joint θ d s k).1 ≤ (sites θ d s).1 := by
    rw [← hm]
    exact single_le_sum (fun i _ => (joint_bracket h.1 d s i).1) (mem_range.mpr hk)
  refine ⟨by positivity,?_⟩
  apply le_trans _ (certified_gain h d s).1
  have hsum : gainRow θ d s ≤ partialInfo (gainRow θ d) s :=
    single_le_sum (fun j _ => (gain_row_bounds h.1 d j).1) (by simp)
  apply le_trans _ hsum
  rw [gain_decomposition h.1 d s hq]
  apply le_trans _ (single_le_sum (f := fun i => residual (joint θ d s i)
    ((sites θ d s).2 / (sites θ d s).1))
    (fun i _ => div_nonneg (sq_nonneg _) (joint_bracket h.1 d s i).1) (mem_range.mpr hk))
  apply (le_div_iff₀ hp).2
  apply le_trans _ (pow_le_pow_left₀ (mul_pos hv hq).le hd 2)
  nlinarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (sites θ d s).1 * v^2 by positivity)]

theorem tilt_bound (a b a' b' L T : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 1-T ≤ b) (hb1 : b ≤ 1)
    (hL : 0 < L) (hT : 0 ≤ T) (ht : T ≤ 1/2) (ht' : T ≤ L/8)
    (hda : L-T ≤ a') (hdb : b' ≤ T) :
    L/4 ≤ (a'*b-a*b') / b^2 := by
  have hb2 : 1/2 ≤ b := by linarith
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < b) 2)).2
  have hu : a*b' ≤ T := (mul_le_mul_of_nonneg_left hdb ha).trans
    (mul_le_of_le_one_left hT ha1)
  have hl : (L-T)*(1/2) ≤ a'*b := mul_le_mul hda hb2 (by norm_num) (by linarith)
  have hv : b^2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hv hL.le]

theorem allele_witness (p l y u g : ℝ) (hp : 0 < p) (hl : 0 < l) (hlp : l ≤ p)
    (hg : 0 < g) (hy : y ≤ p*(u-g)) :
    0 < l*g^2 ∧ l*g^2 ≤ residual (p,y) u := by
  refine ⟨by positivity,?_⟩
  unfold residual
  apply (le_div_iff₀ hp).2
  dsimp
  have he : p*g ≤ -(y-u*p) := by linarith
  have hs := pow_le_pow_left₀ (mul_pos hp hg).le he 2
  nlinarith only [hs,mul_le_mul_of_nonneg_right hlp (show 0 ≤ g^2*p by positivity)]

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
  apply gain_witness h d s (d+1) (by omega) hq _ (by positivity)
  apply (le_div_iff₀ hq).1
  rw [hd]
  exact tilt_bound a b a' b' L T ha ha1 hb hb1 hL hT ht ht' hda hdb

theorem covariance_pair (w f : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : Monotone f)
    (m N : ℕ) (hm : m ≤ N) :
    w 0*w m*(m : ℝ)*(f m-f 0) ≤
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        w i*w j*((j : ℝ)-i)*(f j-f i) := by
  have hterm (i j : ℕ) : 0 ≤ w i*w j*((j : ℝ)-i)*(f j-f i) := by
    rw [mul_assoc]
    apply mul_nonneg (mul_nonneg (hw i) (hw j))
    rcases le_total i j with hij|hji
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) (sub_nonneg.mpr (hf hij))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hji))
      (sub_nonpos.mpr (hf hji))
  have row (i) := single_le_sum (s := range (N+1))
    (fun j _ => hterm i j) (mem_range.mpr (show m < N+1 by omega))
  have allrows := single_le_sum (s := range (N+1))
    (fun i _ => sum_nonneg (s := range (N+1)) (fun j _ => hterm i j))
    (mem_range.mpr (show 0 < N+1 by omega))
  simpa only [Nat.cast_zero,sub_zero] using (row 0).trans allrows

/- Canonical module: Rationality.lean -/
open Finset

def FieldJet (F : Subfield ℝ) (x : Jet) : Prop := x.1 ∈ F ∧ x.2 ∈ F

theorem fieldJet_zero (F : Subfield ℝ) : FieldJet F jzero :=
  ⟨F.zero_mem, F.zero_mem⟩

theorem fieldJet_one (F : Subfield ℝ) : FieldJet F jone :=
  ⟨F.one_mem, F.zero_mem⟩

theorem fieldJet_add {F : Subfield ℝ} {x y : Jet}
    (hx : FieldJet F x) (hy : FieldJet F y) : FieldJet F (jadd x y) :=
  ⟨F.add_mem hx.1 hy.1, F.add_mem hx.2 hy.2⟩

theorem fieldJet_mul {F : Subfield ℝ} {x y : Jet}
    (hx : FieldJet F x) (hy : FieldJet F y) : FieldJet F (jmul x y) :=
  ⟨F.mul_mem hx.1 hy.1, F.add_mem (F.mul_mem hx.2 hy.1) (F.mul_mem hx.1 hy.2)⟩

theorem fieldJet_scale {F : Subfield ℝ} {a : ℝ} {x : Jet}
    (ha : a ∈ F) (hx : FieldJet F x) : FieldJet F (jscale a x) :=
  ⟨F.mul_mem ha hx.1, F.mul_mem ha hx.2⟩

theorem fieldJet_mix {F : Subfield ℝ} {a : ℝ} {x y : Jet}
    (ha : a ∈ F) (hx : FieldJet F x) (hy : FieldJet F y) :
    FieldJet F (jmix a x y) :=
  fieldJet_add (fieldJet_scale ha hx) (fieldJet_scale (F.sub_mem F.one_mem ha) hy)

theorem fieldJet_rates {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F) (j : ℕ) :
    FieldJet F (mutation θ j) ∧ FieldJet F (coalescence θ j) := by
  have hj : (j : ℝ) ∈ F := natCast_mem F j
  have hd := F.add_mem hθ hj
  exact ⟨⟨F.div_mem hθ hd, F.div_mem hj (F.pow_mem hd 2)⟩,
    ⟨F.div_mem hj hd, F.neg_mem (F.div_mem hj (F.pow_mem hd 2))⟩⟩

theorem fieldJet_jointF {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F)
    (f d r s k : ℕ) : FieldJet F (jointF θ f d r s k) := by
  induction f generalizing d r s k with
  | zero =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs <;> first | exact fieldJet_one F | exact fieldJet_zero F
      | succ d => exact fieldJet_zero F
  | succ f ih =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs <;> first | exact fieldJet_one F | exact fieldJet_zero F
      | succ d =>
          have he : active d r ∈ F :=
            F.div_mem (natCast_mem F r) (F.add_mem (natCast_mem F d) (natCast_mem F 2))
          have hb : both d r ∈ F :=
            F.div_mem (natCast_mem F (r*(r-1))) (natCast_mem F ((d+2)*(d+1)))
          by_cases hv : r ≤ d+2 ∧ k ≤ r
          · have hc := fieldJet_mul (fieldJet_rates hθ (d+1)).2
                (fieldJet_mix hb (ih d (r-1) s k) (ih d r s k))
            cases s with
            | zero => simpa only [jointF, if_pos hv] using fieldJet_add hc (fieldJet_zero F)
            | succ s =>
                have hl : FieldJet F (match k with
                    | 0 => jzero | k+1 => jointF θ f (d+1) (r-1) s k) := by
                  cases k
                  · exact fieldJet_zero F
                  · exact ih _ _ _ _
                have hm := fieldJet_mul (fieldJet_rates hθ (d+1)).1
                  (fieldJet_mix he hl (ih (d+1) r s k))
                have hh := fieldJet_add hc hm
                cases k <;> simpa only [jointF, if_pos hv] using! hh
          · simpa only [jointF, if_neg hv] using fieldJet_zero F

theorem fieldJet_sites {F : Subfield ℝ} {θ : ℝ} (hθ : θ ∈ F) (d s : ℕ) :
    FieldJet F (sites θ d s) := by
  have he : jointF θ (d+s) d 0 s 0 = sites θ d s := by
    simpa only [jetSum, Nat.zero_add, sum_range_one, Prod.eta] using!
      jointF_marginal θ (d+s) d 0 s (by omega)
  rw [← he]
  exact fieldJet_jointF hθ _ _ _ _ _

theorem fisher_mem {F : Subfield ℝ} {x : Jet} (hx : FieldJet F x) : fisher x ∈ F :=
  F.div_mem (F.pow_mem hx.2 2) hx.1

/-- The finite computations are rational operations: all endpoints remain
in every subfield containing the two input parameters. -/
theorem endpoints_in_subfield {F : Subfield ℝ} {θ z : ℝ}
    (hθ : θ ∈ F) (hz : z ∈ F) (d M : ℕ) :
    partialInfo (jointRow θ d) M ∈ F ∧ partialInfo (siteRow θ d) M ∈ F ∧
    partialInfo (gainRow θ d) M ∈ F ∧ errorBound θ z d M ∈ F := by
  have hj : ∀ s, jointRow θ d s ∈ F := fun s =>
    F.sum_mem (fun k hk => fisher_mem (fieldJet_jointF hθ (d+s) d (d+1) s k))
  have hs : ∀ s, siteRow θ d s ∈ F := fun s => fisher_mem (fieldJet_sites hθ d s)
  have hd : ∀ j, den θ z (j+1) ∈ F := fun j =>
    F.add_mem (natCast_mem F (j+1)) (F.mul_mem hθ (F.sub_mem F.one_mem hz))
  have hC : C θ d ∈ F := F.sum_mem (fun j hj =>
    F.div_mem F.one_mem (F.add_mem hθ (F.add_mem (natCast_mem F j) F.one_mem)))
  have hG : G θ z d ∈ F := F.prod_mem (fun j hj =>
    F.div_mem (natCast_mem F (j+1)) (hd j))
  have hL : L θ z d ∈ F := F.sum_mem (fun j hj => F.div_mem (F.mul_mem hθ hz) (hd j))
  have hV : V θ z d ∈ F := F.sum_mem (fun j hj =>
    F.div_mem (F.mul_mem (F.mul_mem hθ hz)
      (F.add_mem hθ (F.add_mem (natCast_mem F j) F.one_mem))) (F.pow_mem (hd j) 2))
  refine ⟨F.sum_mem (fun s hs => hj s), F.sum_mem (fun s hs' => hs s),
    F.sum_mem (fun s hs' => F.sub_mem (hj s) (hs s)), ?_⟩
  exact F.div_mem
    (F.mul_mem hG (F.add_mem (F.pow_mem hC 2)
      (F.div_mem (F.add_mem (F.pow_mem hL 2) hV) (F.pow_mem hθ 2)))) (F.pow_mem hz (M+1))

theorem rational_endpoints (θ z : ℚ) (d M : ℕ) :
    (∃ q : ℚ, (q : ℝ) = partialInfo (jointRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = partialInfo (siteRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = partialInfo (gainRow θ d) M) ∧
    (∃ q : ℚ, (q : ℝ) = errorBound θ z d M) := by
  let F : Subfield ℝ := (Rat.castHom ℝ).fieldRange
  have hθ : (θ : ℝ) ∈ F := RingHom.mem_fieldRange_self _ θ
  have hz : (z : ℝ) ∈ F := RingHom.mem_fieldRange_self _ z
  have he := endpoints_in_subfield hθ hz d M
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩

end CertifiedInformationChallenge
