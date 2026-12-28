module

public import GDLPooled.ModelDefs

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Ring.Basic

@[expose] public section

namespace GDLPooled

open scoped ENNReal
open CompleteLattice

noncomputable section

namespace DiscreteLaw

variable {α β : Type*}

theorem supports_pure (a : α) (P : α → Prop) (ha : P a) : (pure a).supports P := by
  classical
  intro b hb
  have h : b = a := by
    by_contra hn
    exact hb (by simp [pure, hn])
  simpa [h] using ha

theorem supports_bind (p : DiscreteLaw α) (q : α → DiscreteLaw β) (P : β → Prop)
    (h : ∀ a, p.weight a ≠ 0 → (q a).supports P) : (p.bind q).supports P := by
  intro b hb
  by_contra hn
  apply hb
  apply tsum_eq_zero_iff.mpr
  intro a
  by_cases hp : p.weight a = 0
  · simp [hp]
  by_cases hq : (q a).weight b = 0
  · simp [hq]
  exact (hn (h a hp b hq)).elim

theorem supports_map (p : DiscreteLaw α) (f : α → β) (P : β → Prop)
    (h : ∀ a, p.weight a ≠ 0 → P (f a)) : (p.map f).supports P :=
  supports_bind p _ P (fun a ha => supports_pure (f a) P (h a ha))

theorem expect_congr (p : DiscreteLaw α) {f g : α → ℝ≥0∞}
    (h : ∀ a, f a = g a) : p.expect f = p.expect g := by
  simp only [expect, h]

theorem expect_congr_on_support (p : DiscreteLaw α) {f g : α → ℝ≥0∞}
    (h : ∀ a, p.weight a ≠ 0 → f a = g a) : p.expect f = p.expect g := by
  apply tsum_congr
  intro a
  by_cases ha : p.weight a = 0
  · simp [ha]
  rw [h a ha]

@[simp] theorem expect_const (p : DiscreteLaw α) (c : ℝ≥0∞) :
    p.expect (fun _ => c) = c := by
  simp only [expect, ENNReal.tsum_mul_right, p.normalized, one_mul]

@[simp] theorem expect_pure (a : α) (f : α → ℝ≥0∞) :
    (pure a).expect f = f a := by
  classical
  simp [expect, pure]

@[simp] theorem expect_bind (p : DiscreteLaw α) (q : α → DiscreteLaw β)
    (f : β → ℝ≥0∞) :
    (p.bind q).expect f = p.expect (fun a => (q a).expect f) := by
  simp only [expect, bind, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  simp only [mul_assoc, ENNReal.tsum_mul_left]

@[simp] theorem expect_map (p : DiscreteLaw α) (g : α → β)
    (f : β → ℝ≥0∞) :
    (p.map g).expect f = p.expect (fun a => f (g a)) := by
  simp only [map, expect_bind, expect_pure]

theorem expect_add (p : DiscreteLaw α) (f g : α → ℝ≥0∞) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp only [expect, mul_add, tsum_add]

theorem expect_mul_const (p : DiscreteLaw α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    p.expect (fun a => f a * c) = p.expect f * c := by
  simp only [expect, ← mul_assoc, ENNReal.tsum_mul_right]

theorem expect_const_mul (p : DiscreteLaw α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  simp only [mul_comm c, expect_mul_const]

theorem expect_mono (p : DiscreteLaw α) {f g : α → ℝ≥0∞}
    (h : ∀ a, f a ≤ g a) : p.expect f ≤ p.expect g := by
  exact tsum_le_tsum (fun a => mul_le_mul_right (h a) _)

@[simp] theorem expect_independent_mul (p : DiscreteLaw α) (q : DiscreteLaw β)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (independent p q).expect (fun s => f s.1 * g s.2) = p.expect f * q.expect g := by
  simp only [independent, expect_bind, expect_map, expect_const_mul, expect_mul_const]

@[simp] theorem expect_independent_left (p : DiscreteLaw α) (q : DiscreteLaw β)
    (f : α → ℝ≥0∞) :
    (independent p q).expect (fun s => f s.1) = p.expect f := by
  simp only [independent, expect_bind, expect_map, expect_const]

@[simp] theorem expect_independent_right (p : DiscreteLaw α) (q : DiscreteLaw β)
    (g : β → ℝ≥0∞) :
    (independent p q).expect (fun s => g s.2) = q.expect g := by
  simp only [independent, expect_bind, expect_map, expect_const]

theorem expect_independent_add_mul (p : DiscreteLaw α) (q : DiscreteLaw β)
    (f g : α → ℝ≥0∞) (h k : β → ℝ≥0∞) :
    (independent p q).expect (fun s => (f s.1 + h s.2) * (g s.1 + k s.2)) =
      p.expect (fun a => f a * g a) + q.expect (fun b => h b * k b) +
        p.expect f * q.expect k + p.expect g * q.expect h := by
  calc
    _ = (independent p q).expect (fun s =>
        f s.1 * g s.1 + h s.2 * k s.2 + f s.1 * k s.2 + g s.1 * h s.2) := by
      apply expect_congr
      intro s
      ring1
    _ = _ := by
      simp only [independent, expect_bind, expect_map, expect_add, expect_const,
        expect_const_mul, expect_mul_const]

end DiscreteLaw

theorem progeny_mean (p : DiscreteLaw ℕ) (n : ℕ) :
    (progeny p n).expect (fun x => (x : ℝ≥0∞)) = n * countMoment p 1 := by
  induction n with
  | zero => simp [progeny]
  | succ n ih =>
    simp only [progeny, DiscreteLaw.expect_bind, DiscreteLaw.expect_map, Nat.cast_add,
      DiscreteLaw.expect_add, DiscreteLaw.expect_const, ih, countMoment, pow_one]
    ring1

end

end GDLPooled
