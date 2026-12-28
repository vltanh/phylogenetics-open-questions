module

public import NetworkPrecision.Common
public import NetworkPrecision.Process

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
variable {γ : Vertex n → ℝ}

def clocks (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) :=
  ∀ v p, p ∈ N.parents v → active N v → u (0,v,p,0) < 1 - Real.exp (-t v p)

def choices (N : BinaryNetwork n X) (γ : Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (b : Reticulation N → Bool) :=
  ∀ h : Reticulation N, b h = true ↔ u (2,h.val,h.val,0) < γ h.val

def proper {n k : ℕ} (u : Noise n k) := ∀ i, u i ∈ Set.Ico (0 : ℝ) 1

omit [DecidableEq X] in
lemma clocks.wait (a : clocks N t u) (e : p ∈ N.parents v) (h : active N v) :
    -Real.log (1-draw (tilt γ u) 0 v p 0) ≤ t v p := by
  have d := a _ _ e h
  have k : Real.exp (-t v p) ≤ 1 - u (0,v,p,0) := by linarith
  have z := Real.log_le_log (Real.exp_pos _) k
  rw [Real.log_exp] at z
  have r : draw (tilt γ u) 0 v p 0 = u (0,v,p,0) := rfl
  rw [r]
  linarith

omit [DecidableEq X] in
lemma BinaryNetwork.pos (N : BinaryNetwork n X) : 0 < Fintype.card X :=
  Fintype.card_pos_iff.mpr N.inhabited

lemma singleton_send (xs : Forest X) (a : xs.length ≤ 1) (t : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (sw : Bool) (v p : Vertex n) :
    send t u sw v p xs = xs := evolve_short a

lemma coupled_send (a : clocks N t u) (g : proper u) (γ : Vertex n → ℝ)
    (b : Reticulation N → Bool) (e : N.parents v = [p])
    (l : xs.length ≤ 2) (d : xs.length = 2 → active N v) :
    send t (tilt γ u) false v p xs = send (fun _ _ => 0) (switching N b) true v p xs ∧
    (send t (tilt γ u) false v p xs).length ≤ 1 := by
  by_cases h : xs.length ≤ 1
  · rw [singleton_send _ h,singleton_send _ h]
    exact ⟨rfl,h⟩
  have eq : xs.length = 2 := by omega
  have act := d eq
  cases xs with
  | nil => simp at eq
  | cons x xs =>
    cases xs with
    | nil => simp at eq
    | cons y ys =>
      simp at eq
      subst ys
      have v' : draw (tilt γ u) 1 v p 0 < 1 := (g (1,v,p,0)).2
      have w := a.wait (γ := γ) (p := p) (by simp [e]) act
      unfold send
      simp only [Bool.false_eq_true,ite_false,ite_true]
      rw [evolve_two N.pos (Or.inr w) v',evolve_two N.pos (Or.inl rfl) (by norm_num)]
      simp

omit [DecidableEq X] in
lemma coupled_groups (d : choices N γ u b) (h : (N.parents v).length = 2)
    (l : xs.length ≤ 1) :
    groups (tilt γ u) false v xs = groups (switching N b) true v xs := by
  have route : draw (tilt γ u) 2 v v 0 < 1 / 2 ↔
      draw (switching N b) 2 v v 0 < 1 / 2 := by
    have q := d ⟨v,h⟩
    change b ⟨v,h⟩ = true ↔ u (2,v,v,0) < γ v at q
    change u (2,v,v,0) + (1/2 - γ v) < 1/2 ↔
      switching N b (2,v,v,0) < 1/2
    by_cases g : b ⟨v,h⟩ = true
    · have := q.mp g
      norm_num [switching,h,g]
      linarith
    have := mt q.mpr g
    norm_num [switching,h,g]
    linarith
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h : xs = [] := by simpa using l
    subst xs
    simp only [groups,List.partition_eq_filter_filter,List.zipIdx_cons,List.zipIdx_nil,
      List.filter_cons,List.filter_nil,Function.comp_apply,Bool.false_eq_true,ite_false,ite_true,route]

omit [DecidableEq X] in
lemma group_lengths (u : Noise n (Fintype.card X)) (v : Vertex n)
    (l : xs.length ≤ 1) :
    ((groups u false v xs).1.map Prod.fst).length ≤ 1 ∧
    ((groups u false v xs).2.map Prod.fst).length ≤ 1 := by
  simp only [groups,List.partition_eq_filter_filter,List.length_map]
  exact ⟨(List.length_filter_le _ _).trans (by simpa),
    (List.length_filter_le _ _).trans (by simpa)⟩

end
end NetworkPrecision
