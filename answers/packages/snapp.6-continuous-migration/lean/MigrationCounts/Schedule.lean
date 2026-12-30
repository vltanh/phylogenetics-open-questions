module

public import MigrationCounts.CalendarDefs
public import MigrationCounts.Pulse
public import MigrationCounts.ClockChange
public import MigrationCounts.Envelope

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

omit [DecidableEq D] in
theorem budget_nn (ss : List (Period D n)) : 0 ≤ budget ss := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    have h := mul_nonneg s.C.positive.le s.time_nn
    exact add_nonneg (div_nonneg (cap_nn h s.tail) (normalizer_pos h s.tail).le) ih

theorem schedule_law (ss : List (Period D n)) (f : Payoff D)
    (hf : Boundary n f) (hs : Consistent n f) :
    Boundary n (schedule ss f) ∧ Consistent n (schedule ss f) := by
  induction ss with
  | nil => exact ⟨hf,hs⟩
  | cons s ss ih =>
    have h := route_boundary s.P _ ih.1
    exact ⟨epoch_boundary s.C _ h _ s.time_nn,
      epoch_consistency s.C _ h.1 (route_consistency s.P _ ih.2) _ s.time_nn⟩

theorem chain_tube (l f u : Payoff D) (ε : ℝ) (he : 0 ≤ ε)
    (h : Tube n l f u ε) (k : ℕ) :
    Tube n (chain R C.rate k l) (chain R C.rate k f) (chain R C.rate k u) ε := by
  have hl : RangeAt n l := fun y hy => by
    obtain ⟨⟨a,b,c,d⟩,_⟩ := h y hy
    exact ⟨a,b.trans (c.trans d)⟩
  have hu : RangeAt n u := fun y hy => by
    obtain ⟨⟨a,b,c,d⟩,_⟩ := h y hy
    exact ⟨a.trans (b.trans c),d⟩
  have hc : CloseAt n u l ε := fun y hy => by
    obtain ⟨⟨_,b,c,_⟩,hw⟩ := h y hy
    rw [abs_of_nonneg (sub_nonneg.mpr (b.trans c))]
    exact hw
  intro x hx
  exact ⟨⟨(chain_range C _ hl k x hx).1, chain_mono C l f (fun y hy => (h y hy).1.2.1) k x hx,
    chain_mono C f u (fun y hy => (h y hy).1.2.2.1) k x hx, (chain_range C _ hu k x hx).2⟩,
    (le_abs_self _).trans (chain_close C u l ε he hc k x hx)⟩

theorem epoch_tube (s : Period D n) (l f u : Payoff D) (ε : ℝ) (he : 0 ≤ ε)
    (h : Tube n l f u ε) :
    Tube n (loEpoch s l) (epoch s.R s.C.rate s.t f) (hiEpoch s u)
      (ε + allowance (s.C.rate * s.t) s.K) := by
  intro x hx
  have hq := mul_nonneg s.C.positive.le s.time_nn
  have hh := fun k => chain_tube s.C l f u ε he h k x hx
  exact ⟨enclosure hq s.tail _ _ _ (fun k => (hh k).1),
    enclosure_width hq s.tail _ _ ε he (fun k => (hh k).2)⟩

theorem schedule_tube (ss : List (Period D n)) (l f u : Payoff D) (ε : ℝ) (he : 0 ≤ ε)
    (h : Tube n l f u ε) :
    Tube n (loSchedule ss l) (schedule ss f) (hiSchedule ss u) (ε + budget ss) := by
  induction ss with
  | nil => simpa [loSchedule, schedule, hiSchedule, budget] using h
  | cons s ss ih =>
    rw [budget, add_comm _ (budget ss), ← add_assoc]
    exact epoch_tube s _ _ _ _ (add_nonneg he (budget_nn ss)) (route_tube s.P _ _ _ _ ih)

omit [DecidableEq D] in
theorem potential_bound (v : D → ℝ) (m : ℝ) (hm : 0 ≤ m) (hv : ∀ d, v d ≤ m)
    (x : Counts D) (hx : size x ≤ n) : potential v x ≤ n * m := by
  have hh : (size x : ℝ) ≤ n := by exact_mod_cast hx
  apply le_trans _ (mul_le_mul_of_nonneg_right hh hm)
  rw [size, Nat.cast_sum, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i.1) (by positivity)

theorem certified {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (m : ℝ) (hm : 0 ≤ m) (hv : ∀ d, v d ≤ m) (ss : List (Period D n)) (k : ℕ) :
    Tube n (lowerLikelihood C ss k) (likelihood C ss) (upperLikelihood C ss k)
      ((1 - ρ / C.rate) ^ k * (n * m) + budget ss) := by
  have hp := sub_nonneg.mpr ((div_le_one C.positive).mpr hc)
  apply schedule_tube ss _ _ _ _ (by positivity)
  intro x hx
  have hh := root_bracket C k x hx
  exact ⟨⟨(chain_range C _ (boundary_terminal D n).1 k x hx).1, hh.1, hh.2,
    (chain_range C (fun _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩) k x hx).2⟩,
    (root_width C h hc k x hx).trans
      (mul_le_mul_of_nonneg_left (potential_bound v m hm hv x hx) (pow_nonneg hp _))⟩

theorem likelihood_law {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (ss : List (Period D n)) :
    Boundary n (likelihood C ss) ∧ Consistent n (likelihood C ss) := by
  exact schedule_law ss _ (root_boundary C) (root_consistency C h hc)

end MigrationCounts
