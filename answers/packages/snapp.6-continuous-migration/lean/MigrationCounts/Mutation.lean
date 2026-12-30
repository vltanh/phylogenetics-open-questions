module

public import MigrationCounts.MutationDefs
public import MigrationCounts.Schedule

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem split_sample (f : Payoff D) (h : Consistent n f) (x : Counts D) (hx : size x ≤ n)
    (i : Tag D) (hi : 0 < x i) :
    f (lose x i) = f x + f (flip x i) := by
  have he : gain (lose x i) i = x := by
    funext j
    by_cases hj : j = i <;> simp [gain, lose, hj, Nat.sub_add_cancel hi]
  have hl := size_lose x i hi
  have hs := h (lose x i) (by omega) i.1
  rcases i with ⟨d,b⟩
  cases b <;> simp [flip, other, ← hs, he, add_comm]

theorem duality (R : Rates D) (f : Payoff D) (h : Consistent n f)
    (x : Counts D) (hx : size x ≤ n) : siteGenerator R f x = generator R f x := by
  apply sum_congr rfl
  intro i _
  rcases Nat.eq_zero_or_pos (x i) with hi | hi
  · simp [hi]
  congr 1
  unfold siteRow rowGenerator proposals rowRate release killed
  rw [split_sample f h x hx i hi]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

theorem site_chain (R : Rates D) (c : ℝ) (f : Payoff D) (h : Consistent n f)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    (siteStep R c)^[k] f x = chain R c k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hs : Consistent n ((siteStep R c)^[k] f) := by
      intro y hy d
      rw [ih _ (by rwa [size_gain]), ih _ (by rwa [size_gain]), ih y hy.le]
      exact chain_consistency R c _ h k _ hy d
    rw [Function.iterate_succ_apply', siteStep, duality R _ hs x hx]
    have he : chain R c (k+1) f = step R c (chain R c k f) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    rw [first_event, ih x hx]
    congr 2
    apply sum_congr rfl
    intro i _
    rcases Nat.eq_zero_or_pos (x i) with hi | hi
    · simp [hi]
    have := size_lose x i hi
    unfold rowGenerator proposals
    rw [ih _ (by omega), ih x hx]
    simp only [fun d => ih (move x i d) (by rwa [size_move x i d hi])]

theorem site_epoch (R : Rates D) (c t : ℝ) (f : Payoff D) (h : Consistent n f)
    (x : Counts D) (hx : size x ≤ n) :
    siteEpoch R c t f x = epoch R c t f x := by
  simp only [siteEpoch, epoch, fun k => site_chain R c f h k x hx]

theorem site_schedule (ss : List (Period D n)) (f : Payoff D)
    (hf : Boundary n f) (h : Consistent n f) (x : Counts D) (hx : size x ≤ n) :
    siteSchedule ss f x = schedule ss f x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    have ht : ∀ y, size y ≤ n →
        route s.P (siteSchedule ss f) y = route s.P (schedule ss f) y := by
      intro y hy
      exact le_antisymm
        (by simpa using route_mono s.P (siteSchedule ss f) (schedule ss f) 0 (fun z hz => by rw [ih z hz, add_zero]) y hy)
        (by simpa using route_mono s.P (schedule ss f) (siteSchedule ss f) 0 (fun z hz => by rw [ih z hz, add_zero]) y hy)
    have hg : Consistent n (route s.P (siteSchedule ss f)) := by
      intro y hy d
      rw [ht _ (by rwa [size_gain]), ht _ (by rwa [size_gain]), ht _ hy.le]
      exact route_consistency _ _ (schedule_law ss f hf h).2 y hy d
    rw [siteSchedule, site_epoch s.R _ _ _ hg x hx, schedule]
    unfold epoch
    have he (k : ℕ) : chain s.R s.C.rate k (route s.P (siteSchedule ss f)) x =
        chain s.R s.C.rate k (route s.P (schedule ss f)) x :=
      le_antisymm (chain_mono s.C _ _ (fun y hy => (ht y hy).le) k x hx)
        (chain_mono s.C _ _ (fun y hy => (ht y hy).ge) k x hx)
    simp only [he]

theorem site_likelihood {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (ss : List (Period D n)) (x : Counts D) (hx : size x ≤ n) :
    siteGenerator R (stationary R C.rate) x = 0 ∧
    siteSchedule ss (stationary R C.rate) x = likelihood C ss x := by
  have hs := root_consistency C h hc
  exact ⟨(duality R _ hs x hx).trans (root_generator C x hx),
    site_schedule ss _ (root_boundary C) hs x hx⟩

end MigrationCounts
