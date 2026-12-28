module

public import NetworkPrecision.Couple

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

def invariant (N : BinaryNetwork n X) (vs : List (Vertex n)) (st : State n X) :=
  ∀ w, (st w).length + owes N vs w ≤ out N w

omit [Fintype X] in
lemma put_one (vs : List (Vertex n)) (r : invariant N (v :: vs) st)
    (d : N.parents v = [p]) (u : xs.length ≤ 1) :
    invariant N vs (put st p xs) := by
  intro w
  have m := r w
  rw [owes_cons,d] at m
  by_cases g : w = p
  · subst w
    simp [put] at *
    omega
  simp [put,g] at *
  omega

omit [Fintype X] in
lemma put_pair {ys : Forest X} (vs : List (Vertex n)) (r : invariant N (v :: vs) st)
    (d : N.parents v = [p,q]) (ne : p ≠ q) (u : xs.length ≤ 1) (l : ys.length ≤ 1) :
    invariant N vs (put (put st p xs) q ys) := by
  intro w
  have m := r w
  rw [owes_cons,d] at m
  by_cases g : w = p
  · subst w
    simp [put,ne] at *
    omega
  by_cases b : w = q
  · subst w
    simp [put,Ne.symm ne] at *
    omega
  simp [put,g,b] at *
  omega

lemma step_agrees {vs : List (Vertex n)} (r : invariant N (v :: vs) st)
    (c : clocks N t u) (h : choices N γ u b) (s : proper u) :
    step N t (tilt γ u) false st v =
      step N (fun _ _ => 0) (switching N b) true st v ∧
    invariant N vs (step N t (tilt γ u) false st v) := by
  have w : (st v).length ≤ out N v := by have := r v;omega
  rcases N.cases v with ⟨e,m,_⟩|⟨p,e,_⟩|⟨p,q,e,d,f⟩
  · subst v
    simp [step,e,births_last]
    intro y
    have z := r y
    rw [owes_cons,e] at z
    simpa using z
  · have l : (st v ++ births N v).length ≤ 2 := by
      rw [List.length_append]
      have := births_bound N v
      omega
    have a (m : (st v ++ births N v).length = 2) : active N v := by
      refine ⟨by simp [e],?_⟩
      rintro ⟨x,rfl⟩
      rw [(N.tip x).2] at w
      simp [births_tip] at m
      omega
    obtain ⟨eq,k⟩ := coupled_send c s γ b e l a
    simpa only [step,e,← eq,eq_self_iff_true,true_and] using put_one vs r e k
  have g := births_two (N := N) (v := v) (by simp [e])
  have a : (st v).length ≤ 1 := by omega
  have z := coupled_groups h (v := v) (by simp [e]) a
  obtain ⟨u',w'⟩ := group_lengths (tilt γ u) v a
  simp only [step,e,g,List.append_nil,← z,singleton_send _ u',singleton_send _ w']
  exact ⟨trivial,put_pair vs r e d u' w'⟩

lemma all_agree (vs : List (Vertex n)) (r : invariant N vs st)
    (c : clocks N t u) (h : choices N γ u b) (s : proper u) :
    vs.foldl (step N t (tilt γ u) false) st =
      vs.foldl (step N (fun _ _ => 0) (switching N b) true) st ∧
    invariant N [] (vs.foldl (step N t (tilt γ u) false) st) := by
  induction vs generalizing st with
  | nil => exact ⟨rfl,r⟩
  | cons v vs ih =>
    obtain ⟨eq,k⟩ := step_agrees r c h s
    rw [List.foldl_cons,List.foldl_cons,← eq]
    exact ih k

lemma finish_agrees (b : Reticulation N → Bool) (γ : Vertex n → ℝ)
    (s : proper u) (l : xs.length ≤ 2) :
    finish (tilt γ u) false xs = finish (switching N b) true xs := by
  by_cases h : xs.length ≤ 1
  · simp only [finish,evolve_short h]
  cases xs with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      simp at l
      subst ys
      have p : draw (tilt γ u) 1 (Fin.last n) (Fin.last n) 0 < 1 :=
        (s (1,Fin.last n,Fin.last n,0)).2
      simp only [finish,Bool.false_eq_true,ite_false,ite_true,
        evolve_two N.pos (Or.inl rfl) p,evolve_two (pair := fun _ => 0) N.pos (Or.inl rfl) (by norm_num)]

lemma coupling (c : clocks N t u) (h : choices N γ u b) (s : proper u) :
    gene N t γ u = switchTree N b := by
  have r : invariant N (order n) (fun _ => []) := by simp [invariant,out]
  obtain ⟨eq,k⟩ := all_agree _ r c h s
  have g := k (Fin.last n)
  have f := N.fan (Fin.last n)
  rw [ite_eq_left rfl] at f
  rw [gene,switch,emit,emit,ancestry,ancestry,← eq]
  exact finish_agrees b γ s (by omega)

end
end NetworkPrecision
