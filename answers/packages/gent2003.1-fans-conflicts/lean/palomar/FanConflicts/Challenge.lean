module
public import Mathlib
public section
open scoped Classical

namespace FanConflicts

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℕ
abbrev Hierarchy (n : ℕ) := Finset (Finset (Fin n))

def tree {n : ℕ} (H : Hierarchy n) : Prop :=
  Finset.univ ∈ H ∧ (∀ i : Fin n, {i} ∈ H) ∧ (∀ C ∈ H, C.Nonempty) ∧
    ∀ C ∈ H, ∀ K ∈ H, C ⊆ K ∨ K ⊆ C ∨ Disjoint C K

noncomputable def cluster {n : ℕ} (H : Hierarchy n) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => ∀ C ∈ H, i ∈ C → j ∈ C → k ∈ C)

noncomputable def encode {n : ℕ} (H : Hierarchy n) : Matrix n :=
  fun i j => n - (cluster H i j).card

def admissible {n : ℕ} (D : Matrix n) : Prop :=
  (∀ i j, D i j = D j i) ∧ (∀ i, D i i = n-1) ∧
  (∀ i j, i ≠ j → D i j ≤ n-2) ∧ (∀ i j k, min (D i j) (D j k) ≤ D i k)

def ball {n : ℕ} (D : Matrix n) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => D i j ≤ D i k)

def rank {n : ℕ} (D : Matrix n) : Matrix n :=
  fun i j => (Finset.univ.filter (fun k => D i k < D i j)).card

def decode {n : ℕ} (D : Matrix n) : Hierarchy n :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun p => ball D p.1 p.2

structure Observation (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  hardFan : Bool
  distinct : [a,b,c].Nodup

def agrees {n : ℕ} (D : Matrix n) (o : Observation n) : Prop :=
  let p := D o.a o.b
  let q := D o.a o.c
  let r := D o.b o.c
  if o.hardFan then p = q ∧ q = r else p > q ∧ q = r

noncomputable def treeAgrees {n : ℕ} (H : Hierarchy n) (o : Observation n) : Prop :=
  let p := cluster H o.a o.b
  let q := cluster H o.a o.c
  let r := cluster H o.b o.c
  if o.hardFan then p = q ∧ q = r else p ⊂ q ∧ q = r

abbrev Votes (n : ℕ) := List (Observation n × ℕ)
noncomputable def total {n : ℕ} (P : Observation n → Prop) (w : Votes n) : ℕ :=
  (w.map fun v => if P v.1 then v.2 else 0).sum

end FanConflicts

namespace FanConflictsChallenge
open FanConflicts

theorem normalize (n : ℕ) (hn : 2 ≤ n) (D : Matrix n) (hD : admissible D) :
    tree (decode D) ∧ encode (decode D) = rank D ∧
      ∀ o : Observation n, agrees D o ↔ treeAgrees (decode D) o := by
  sorry

theorem inverse (n : ℕ) (hn : 2 ≤ n) (H : Hierarchy n) (hH : tree H) :
    admissible (encode H) ∧ rank (encode H) = encode H ∧ decode (encode H) = H := by
  sorry

theorem score_fibre (n : ℕ) (hn : 2 ≤ n) (w : Votes n) (s : ℕ) :
    Set.BijOn (encode (n := n))
      {H | tree H ∧ total (treeAgrees H) w = s}
      {D | admissible D ∧ rank D = D ∧ total (agrees D) w = s} := by
  sorry

end FanConflictsChallenge
