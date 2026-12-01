module
public import Mathlib
public section
open scoped Classical
namespace ThresholdCP

abbrev Rel (n : ℕ) := Fin n → Fin n → Prop
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℕ

structure Triple (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  distinct : [a,b,c].Nodup

structure Interval (n H : ℕ) where
  a : Fin n
  b : Fin n
  distinct : a ≠ b
  lo : ℕ
  hi : ℕ
  bounds : lo ≤ hi ∧ hi ≤ H

structure Input (n H : ℕ) where
  triples : List (Triple n)
  fans : List (Triple n)
  bounds : List (Interval n H)

def feasible {n H : ℕ} (P : Input n H) (D : Matrix n) : Prop :=
  (∀ i j, D i j = D j i) ∧ (∀ i, D i i = H+1) ∧
  (∀ i j, i ≠ j → D i j ≤ H) ∧ (∀ i j k, min (D i j) (D j k) ≤ D i k) ∧
  (∀ t ∈ P.triples, D t.a t.b > D t.a t.c ∧ D t.a t.c = D t.b t.c) ∧
  (∀ t ∈ P.fans, D t.a t.b = D t.a t.c ∧ D t.a t.c = D t.b t.c) ∧
  (∀ b ∈ P.bounds, b.lo ≤ D b.a b.b ∧ D b.a b.b ≤ b.hi)

def closed {n H : ℕ} (P : Input n H) (prev E : Rel n) (h : ℕ) : Prop :=
  Equivalence E ∧
  (∀ b ∈ P.bounds, h ≤ b.lo → E b.a b.b) ∧
  (∀ t ∈ P.triples, prev t.a t.c → E t.a t.b) ∧
  (∀ t ∈ P.triples, E t.a t.c ↔ E t.b t.c) ∧
  (∀ t ∈ P.fans, (E t.a t.b ↔ E t.a t.c) ∧ (E t.a t.c ↔ E t.b t.c))

def layers {n H : ℕ} (P : Input n H) : ℕ → Rel n
  | 0 => fun _ _ => True
  | h+1 => fun i j => ∀ E : Rel n, closed P (layers P h) E (h+1) → E i j

def accepted {n H : ℕ} (P : Input n H) : Prop :=
  (∀ h ≤ H+1, ∀ b ∈ P.bounds, b.hi < h → ¬ layers P h b.a b.b) ∧
  (∀ i j, layers P (H+1) i j → i = j)

noncomputable def depth {n H : ℕ} (P : Input n H) (i j : Fin n) : ℕ :=
  ((Finset.range (H+2)).filter (fun h => layers P h i j)).sup id

end ThresholdCP

namespace ThresholdCPChallenge
open ThresholdCP

theorem nested (n H : ℕ) (P : Input n H) (h : ℕ) :
    Equivalence (layers P h) ∧ ∀ i j, layers P (h+1) i j → layers P h i j := by
  sorry

theorem sound (n H : ℕ) (P : Input n H) (D : Matrix n) (hf : feasible P D)
    (h : ℕ) (hh : h ≤ H+1) (i j : Fin n) (hij : layers P h i j) :
    h ≤ D i j := by
  sorry

theorem feasibility (n H : ℕ) (P : Input n H) :
    accepted P ↔ ∃ D : Matrix n, feasible P D := by
  sorry

theorem least (n H : ℕ) (P : Input n H) (ha : accepted P) :
    feasible P (depth P) ∧ ∀ D : Matrix n, feasible P D → ∀ i j, depth P i j ≤ D i j := by
  sorry

theorem move_bound (n k : ℕ) (size : ℕ → ℕ) (hstart : 1 ≤ size 0)
    (hd : ∀ j < k, 2 * size j ≤ size (j+1)) (hend : size k ≤ n) :
    2^k ≤ n := by
  sorry

end ThresholdCPChallenge
