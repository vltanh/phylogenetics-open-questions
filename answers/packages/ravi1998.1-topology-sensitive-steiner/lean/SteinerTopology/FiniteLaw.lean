import Mathlib

/-!
A finite probability law built from deterministic values and uniform finite choices.
No measure-theoretic, independence, or averaging assumption is supplied by callers:
`bind` and `pi` construct the complete finite experiment.
-/

namespace SteinerTopology

universe u v

inductive Law (α : Type u) where
  | pure (value : α)
  | split (n : ℕ) (branches : Fin (n + 1) → Law α)

namespace Law

variable {α : Type u} {β : Type v}

noncomputable def expect : Law α → (α → ℝ) → ℝ
  | .pure x, f => f x
  | .split n P, f => (∑ i, expect (P i) f) / (n + 1)

def Mem (x : α) : Law α → Prop
  | .pure y => x = y
  | .split _ P => ∃ i, Mem x (P i)

def bind : Law α → (α → Law β) → Law β
  | .pure x, f => f x
  | .split n P, f => .split n (fun i => bind (P i) f)

def map (P : Law α) (f : α → β) : Law β := P.bind (fun x => .pure (f x))

def uniform {n : ℕ} (f : Fin (n + 1) → α) : Law α :=
  .split n (fun i => .pure (f i))

/-- Independent product, constructed through repeated binding. -/
def pi : {n : ℕ} → {A : Fin n → Type u} → ((i : Fin n) → Law (A i)) →
    Law ((i : Fin n) → A i)
  | 0, _, _ => .pure (fun i => Fin.elim0 i)
  | n + 1, A, P => (P 0).bind (fun x =>
      (pi (fun i : Fin n => P i.succ)).map (fun xs => Fin.cons x xs))

@[simp] theorem expect_pure (x : α) (f : α → ℝ) : expect (.pure x) f = f x := rfl

@[simp] theorem expect_const (P : Law α) (c : ℝ) : P.expect (fun _ => c) = c := by
  induction P with
  | pure x => rfl
  | split n P ih =>
    simp only [expect, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

@[simp] theorem expect_add (P : Law α) (f g : α → ℝ) :
    P.expect (fun x => f x + g x) = P.expect f + P.expect g := by
  induction P with
  | pure x => rfl
  | split n P ih => simp [expect, ih, Finset.sum_add_distrib, add_div]

@[simp] theorem expect_mul (P : Law α) (c : ℝ) (f : α → ℝ) :
    P.expect (fun x => c * f x) = c * P.expect f := by
  induction P with
  | pure x => rfl
  | split n P ih => simp [expect, ih, ← Finset.mul_sum, mul_div_assoc]

@[simp] theorem expect_bind (P : Law α) (Q : α → Law β) (f : β → ℝ) :
    (P.bind Q).expect f = P.expect (fun x => (Q x).expect f) := by
  induction P with
  | pure x => rfl
  | split n P ih => simp only [bind, expect, ih]

@[simp] theorem expect_map (P : Law α) (f : α → β) (g : β → ℝ) :
    (P.map f).expect g = P.expect (fun x => g (f x)) := by
  simp [map]

@[simp] theorem mem_bind (P : Law α) (Q : α → Law β) (y : β) :
    Mem y (P.bind Q) ↔ ∃ x, Mem x P ∧ Mem y (Q x) := by
  induction P with
  | pure x => simp [bind, Mem]
  | split n P ih =>
    simp only [bind, Mem, ih]
    constructor
    · rintro ⟨i, x, hx, hy⟩
      exact ⟨x, ⟨i, hx⟩, hy⟩
    · rintro ⟨x, ⟨i, hx⟩, hy⟩
      exact ⟨i, x, hx, hy⟩

@[simp] theorem mem_map (P : Law α) (f : α → β) (y : β) :
    Mem y (P.map f) ↔ ∃ x, Mem x P ∧ y = f x := by
  simp [map, mem_bind, Mem]

@[simp] theorem mem_uniform {n : ℕ} (f : Fin (n + 1) → α) (y : α) :
    Mem y (uniform f) ↔ ∃ i, y = f i := Iff.rfl

/-- Pointwise inequalities need hold only on outcomes of the actual experiment. -/
theorem expect_mono_on (P : Law α) (f g : α → ℝ)
    (h : ∀ x, Mem x P → f x ≤ g x) : P.expect f ≤ P.expect g := by
  induction P with
  | pure x => exact h x rfl
  | split n P ih =>
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    exact ih i (fun x hx => h x ⟨i, hx⟩)

/-- Every finite experiment has a realized outcome no greater than its mean. -/
theorem exists_mem_le (P : Law α) (f : α → ℝ) :
    ∃ x, Mem x P ∧ f x ≤ P.expect f := by
  induction P with
  | pure x => exact ⟨x, rfl, le_rfl⟩
  | split n P ih =>
    have havg : ∃ i, (P i).expect f ≤ (∑ j, (P j).expect f) / (n + 1) := by
      by_contra hn
      push_neg at hn
      have hs := Finset.sum_lt_sum
        (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => (hn i).le)
        ⟨0, Finset.mem_univ _, hn 0⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hs
      have hd : (n : ℝ) + 1 ≠ 0 := by positivity
      have he : ((n + 1 : ℕ) : ℝ) * ((∑ j, (P j).expect f) / (n + 1)) =
          ∑ j, (P j).expect f := by
        push_cast
        field_simp
      linarith
    rcases havg with ⟨i, hi⟩
    rcases ih i with ⟨x, hx, hfx⟩
    exact ⟨x, ⟨i, hx⟩, hfx.trans hi⟩

theorem mem_pi {n : ℕ} {A : Fin n → Type u} (P : (i : Fin n) → Law (A i))
    (xs : (i : Fin n) → A i) (h : Mem xs (pi P)) :
    ∀ i, Mem (xs i) (P i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [pi, mem_bind, mem_map] at h
    rcases h with ⟨x, hx, ys, hys, rfl⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using ih (fun j : Fin n => P j.succ) ys hys j

/-- Additive observables of independently sampled child outcomes separate exactly. -/
theorem expect_pi_sum {n : ℕ} {A : Fin n → Type u} (P : (i : Fin n) → Law (A i))
    (f : (i : Fin n) → A i → ℝ) :
    (pi P).expect (fun xs => ∑ i, f i (xs i)) = ∑ i, (P i).expect (f i) := by
  induction n with
  | zero => simp [pi]
  | succ n ih =>
    simp only [pi, expect_bind, expect_map, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    simp only [expect_add, expect_const, ih]

end Law
end SteinerTopology
