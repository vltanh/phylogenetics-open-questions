import HeightCount.Defs

namespace HeightCount
open Polynomial

-- Enumerate one representative of each unordered pair from a list of distinct
-- representatives. The manuscript proves the correspondence to tree shapes.

-- Auxiliary list distributivity lemmas; all sums preserve multiplicity.
theorem sum_scale {α : Type} (l : List α) (f : α → P) (c : P) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem sum_flat {α β : Type} (l : List α) (g : α → List β) (f : β → P) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.flatMap, List.map_append, List.sum_append, ih, Function.comp_def]

theorem pair_identity {α : Type} (l : List α) (w : α → P) :
    2 * ((pairs l).map fun p => w p.1 * w p.2).sum =
      (l.map w).sum ^ 2 + (l.map fun a => w a ^ 2).sum := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    simp only [pairs, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]
    rw [sum_scale]
    linear_combination ih

theorem half_two : half * 2 = 1 := by
  calc
    half * 2 = C (1 / 2 : ℚ) * C (2 : ℚ) := by rw [half, C_ofNat]
    _ = C ((1 / 2 : ℚ) * 2) := (map_mul C _ _).symm
    _ = 1 := by norm_num

theorem gen_succ (h : ℕ) (x : P) :
    gen (h+1) x = x + half * gen h x ^ 2 + half * gen h (x^2) := by
  have hm : (fun p : Tree × Tree => x ^ leaves (.fork p.1 p.2)) =
      (fun p => x ^ leaves p.1 * x ^ leaves p.2) := by
    funext p
    simp [leaves, pow_add]
  have hd : (fun t : Tree => (x ^ leaves t)^2) =
      (fun t => (x^2)^leaves t) := by
    funext t
    simp only [← pow_mul]
    rw [Nat.mul_comm (leaves t) 2]
  have hp := pair_identity (shapes h) (fun t => x ^ leaves t)
  rw [hd] at hp
  change 2 * ((pairs (shapes h)).map
    (fun p => x ^ leaves p.1 * x ^ leaves p.2)).sum =
      gen h x ^ 2 + gen h (x^2) at hp
  unfold gen at ⊢
  simp only [shapes, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [hm]
  simp only [leaves, pow_one]
  -- Rewrite the right side as the abstract polynomial, then use the pair sum.
  change x + ((pairs (shapes h)).map
    (fun p => x ^ leaves p.1 * x ^ leaves p.2)).sum =
      x + half * gen h x ^ 2 + half * gen h (x^2)
  calc
    _ = x + half * (2 * ((pairs (shapes h)).map
      (fun p => x ^ leaves p.1 * x ^ leaves p.2)).sum) := by
        rw [← mul_assoc, half_two, one_mul]
    _ = _ := by rw [hp]; ring

theorem gen_eq (h : ℕ) (x : P) : gen h x = F h x := by
  induction h generalizing x with
  | zero => simp [gen, shapes, leaves, F]
  | succ h ih => rw [gen_succ, F, ih x, ih (x^2)]

-- Each history is (emitted exponent, next frontier, rational weight).

theorem value_append (h : ℕ) (x : P) (a b : List ℕ) :
    value h x (a++b) = value h x a * value h x b := by
  simp [value, List.map_append, List.prod_append]

theorem term_combine (h : ℕ) (x : P) (t u : Term) :
    termValue h x (combine t u) = termValue h x t * termValue h x u := by
  simp only [termValue, combine, map_mul, pow_add, value_append]
  ring

theorem one_factor (h w : ℕ) (x : P) :
    ((choices w).map (termValue h x)).sum = F (h+1) (x^w) := by
  have hw : 2*w = w*2 := Nat.mul_comm 2 w
  simp [choices, termValue, value, F, half, hw, pow_mul]
  <;> ring

theorem expand_eq (h : ℕ) (x : P) (ws : List ℕ) :
    ((expand ws).map (termValue h x)).sum = value (h+1) x ws := by
  induction ws with
  | nil => simp [expand, termValue, value]
  | cons w ws ih =>
    rw [expand, sum_flat]
    simp only [List.map_map, Function.comp_def, term_combine, sum_scale, ih]
    have hs : (fun t : Term => termValue h x t * value (h+1) x ws) =
      (fun t => value (h+1) x ws * termValue h x t) := by
        funext t
        exact mul_comm _ _
    rw [hs, sum_scale, one_factor]
    simp [value, mul_comm]

-- The list enumerates all paths of exactly h rounds, not tree counts.

theorem finish_advance (x : P) (t u : Term) :
    finish x (advance t u) = (C t.2.2 * x^t.1) * finish x u := by
  simp only [finish, advance, map_mul, Nat.add_assoc, pow_add]
  ring

theorem value_zero (x : P) (ws : List ℕ) :
    value 0 x ws = x^ws.sum := by
  induction ws with
  | nil => simp [value]
  | cons w ws ih =>
    change x^w * value 0 x ws = x^(w+ws.sum)
    rw [ih, pow_add]

theorem history_identity (h : ℕ) (ws : List ℕ) (x : P) :
    ((histories h ws).map (finish x)).sum = value h x ws := by
  induction h generalizing ws with
  | zero => simp [histories, finish, value_zero]
  | succ h ih =>
    rw [histories, sum_flat]
    simp only [List.map_map, Function.comp_def, finish_advance, sum_scale, ih]
    exact expand_eq h x ws

theorem coeff_list {α : Type} (l : List α) (f : α → P) (n : ℕ) :
    ((l.map f).sum).coeff n = (l.map fun a => (f a).coeff n).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Polynomial.coeff_add, ih]

theorem coeff_finish (t : Term) (n : ℕ) :
    (finish X t).coeff n =
      if n = t.1 + t.2.1.sum then t.2.2 else 0 := by
  rw [finish, Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.coeff_monomial_apply, eq_comm]

-- The exact uncompressed form of the paper's closed sum.
-- The shape enumeration and array compression correspondence are proved in the paper.
theorem closed_count (h n : ℕ) :
    (gen h X).coeff n =
      ((histories h [1]).map fun t =>
        if n = t.1 + t.2.1.sum then t.2.2 else 0).sum := by
  have hi := history_identity h [1] (X : P)
  have hf : value h X [1] = F h X := by simp [value]
  rw [hf] at hi
  rw [gen_eq, ← hi, coeff_list]
  simp only [coeff_finish]

end HeightCount
