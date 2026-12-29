module

public import NetworkPrecision.Network

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}

def send (t : Vertex n → Vertex n → ℝ) (u : Noise n (Fintype.card X)) (sw : Bool)
    (v p : Vertex n) (xs : Forest X) :=
  evolve (draw u 0 v p) (if sw then fun _ => 0 else draw u 1 v p)
    sw (Fintype.card X) 0 (t v p) xs

def groups (u : Noise n (Fintype.card X)) (sw : Bool) (v : Vertex n) (xs : Forest X) :=
  (xs.zipIdx 0).partition fun item : Lineage X × Nat =>
    decide (draw u 2 v v (if sw then 0 else item.2) < 1 / 2)

def step (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (sw : Bool) (st : State n X) (v : Vertex n) : State n X :=
  let xs := st v ++ births N v
  match N.parents v with
  | [p] => put st p (send t u sw v p xs)
  | [p,q] =>
    let parts := groups u sw v xs
    let left := send t u sw v p (parts.1.map Prod.fst)
    let right := send t u sw v q (parts.2.map Prod.fst)
    put (put st p left) q right
  | _ => Function.update st v xs

def finish (u : Noise n (Fintype.card X)) (sw : Bool) (xs : Forest X) : Clades X :=
  let r := Fin.last n
  let pair := if sw then fun _ => 0 else draw u 1 r r
  let final := evolve (fun _ => 0) pair true (Fintype.card X) 0 0 xs
  final.foldl (fun seen branch => seen ∪ branch.clades) ∅

def switching (N : BinaryNetwork n X) (b : Reticulation N → Bool) : Noise n (Fintype.card X) :=
  fun (tag,v,_,_) => if tag = 2 then
    if hv : (N.parents v).length = 2 then
      if b ⟨v,hv⟩ then 0 else 3 / 4
    else 0
  else 0

lemma ancestry (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (sw : Bool) :
    ancestralState N t u sw = (order n).foldl (step N t u sw) (fun _ => []) := by rfl

lemma emit (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (sw : Bool) :
    emittedTree N t u sw = finish u sw ((ancestralState N t u sw) (Fin.last n)) := by rfl

lemma switch (N : BinaryNetwork n X) (b : Reticulation N → Bool) :
    switchTree N b = emittedTree N (fun _ _ => 0) (switching N b) true := by rfl

omit [Fintype X]

lemma merge_two {z : ℝ} (w : z < 1) : mergeAt z [x,y] = [merge x y] := by
  have d : pairIndices 2 = [(0,1)] := by decide
  unfold mergeAt
  simp [d,Nat.floor_eq_zero.mpr w]

lemma evolve_short {clock pair : ℕ → ℝ} {sw : Bool} {k j : ℕ} {L : ℝ}
    (a : xs.length ≤ 1) : evolve clock pair sw k j L xs = xs := by
  cases k <;> simp [evolve,show xs.length < 2 by omega]

lemma evolve_two {clock pair : ℕ → ℝ} {sw : Bool} {k : ℕ} {L : ℝ}
    (a : 0 < k) (d : sw = true ∨ -Real.log (1-clock 0) ≤ L) (p : pair 0 < 1) :
    evolve clock pair sw k 0 L [x,y] = [merge x y] := by
  cases k with
  | zero => omega
  | succ k =>
    rw [evolve]
    norm_num [d,merge_two p]
    exact evolve_short (by simp)

end
end NetworkPrecision
