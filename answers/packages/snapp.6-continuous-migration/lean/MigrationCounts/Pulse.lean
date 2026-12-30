module

public import MigrationCounts.Routing

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {n : ℕ}

theorem route_mono (P : Parents D) (f g : Payoff D) (ε : ℝ)
    (h : ∀ y, size y ≤ n → f y ≤ g y + ε)
    (x : Counts D) (hx : size x ≤ n) : route P f x ≤ route P g x + ε := by
  have aux (xs : List (Tag D)) (b : Counts D) (hb : size b + xs.length ≤ n) :
      assign P f xs b ≤ assign P g xs b + ε := by
    induction xs generalizing b with
    | nil => exact h b (by simpa using hb)
    | cons i xs ih =>
      rw [assign, assign]
      calc
        _ ≤ ∑ d, P.p i.1 d * (assign P g xs (gain b (d,i.2)) + ε) := by
          apply sum_le_sum
          intro d _
          apply mul_le_mul_of_nonneg_left _ (P.nn _ _)
          apply ih
          rw [size_gain]
          rw [List.length_cons] at hb
          omega
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, P.rows, one_mul]
  exact aux (items x) 0 (by simpa [items_length, show size (0 : Counts D) = 0 by simp [size]])

theorem route_constant (P : Parents D) (a : ℝ) (x : Counts D) :
    route P (fun _ => a) x = a := by
  have h (xs : List (Tag D)) (b : Counts D) : assign P (fun _ => a) xs b = a := by
    induction xs generalizing b with
    | nil => rfl
    | cons i xs ih => simp only [assign, ih, ← sum_mul, P.rows, one_mul]
  exact h _ _

theorem route_range (P : Parents D) (f : Payoff D) (hf : RangeAt n f) :
    RangeAt n (route P f) := by
  intro x hx
  constructor
  · have h := route_mono P (fun _ => 0) f 0 (fun y hy => by simpa using (hf y hy).1) x hx
    rwa [route_constant, add_zero] at h
  · have h := route_mono P f (fun _ => 1) 0 (fun y hy => by simpa using (hf y hy).2) x hx
    rwa [route_constant, add_zero] at h

theorem route_boundary (P : Parents D) (f : Payoff D) (hf : Boundary n f) :
    Boundary n (route P f) := by
  refine ⟨route_range P f hf.1, ?_⟩
  intro x hx
  rw [route, List.eq_nil_of_length_eq_zero ((items_length x).trans hx), assign]
  exact hf.2 _ (by simp [size])

theorem route_tube (P : Parents D) (l f u : Payoff D) (ε : ℝ) (h : Tube n l f u ε) :
    Tube n (route P l) (route P f) (route P u) ε := by
  have hl : RangeAt n l := fun y hy => by
    obtain ⟨⟨a,b,c,d⟩,_⟩ := h y hy
    exact ⟨a,b.trans (c.trans d)⟩
  have hu : RangeAt n u := fun y hy => by
    obtain ⟨⟨a,b,c,d⟩,_⟩ := h y hy
    exact ⟨a.trans (b.trans c),d⟩
  intro x hx
  have h₁ := route_mono P l f 0 (fun y hy => by simpa using (h y hy).1.2.1) x hx
  have h₂ := route_mono P f u 0 (fun y hy => by simpa using (h y hy).1.2.2.1) x hx
  have h₃ := route_mono P u l ε (fun y hy => by
    have : u y - l y ≤ ε := (h y hy).2
    linarith) x hx
  exact ⟨⟨(route_range P l hl x hx).1, by simpa using h₁, by simpa using h₂,
    (route_range P u hu x hx).2⟩, by unfold Width; linarith⟩

theorem route_consistency (P : Parents D) (f : Payoff D) (hf : Consistent n f) :
    Consistent n (route P f) := by
  have h (xs : List (Tag D)) (d : D) (b : Counts D) (hb : size b + xs.length < n) :
      assign P f xs (gain b (d,false)) + assign P f xs (gain b (d,true)) = assign P f xs b := by
    induction xs generalizing b with
    | nil => exact hf b (by simpa using hb) d
    | cons i xs ih =>
      rw [List.length_cons] at hb
      rw [assign, assign, assign, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← mul_add, gain_comm b (d,false), gain_comm b (d,true), ih _ (by rw [size_gain]; omega)]
  intro x hx d
  have h₁ (e : Bool) : route P f (gain x (d,e)) = assign P f ((d,e) :: items x) 0 := by
    rw [← route_exact, tally_cons, tally_items]
  rw [h₁, h₁, assign, assign, ← sum_add_distrib]
  simp only [← mul_add, fun j => h (items x) j 0
    (by simpa [items_length, show size (0 : Counts D) = 0 by simp [size]]), ← sum_mul,
    P.rows, one_mul, route]

end MigrationCounts
