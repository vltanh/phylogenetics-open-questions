module

public import WholeGeneML.Tape
public import WholeGeneML.EM

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P R : Type}

lemma refreshed (x : P → ℝ) (σ : R → Circuit P) (i : R) (u : Gate P R) :
    Function.update (fun i => (σ i).value x) i (u.calculate x (fun i => (σ i).value x)) =
      fun r => (Function.update σ i (u.read σ) r).value x := by
  funext r
  by_cases h : r = i
  · subst r;rw [Function.update_self,Function.update_self]
    cases u <;> rfl
  simp [Function.update_of_ne h]

lemma computed (x : P → ℝ) (σ : R → Circuit P) (t : Tape P R) :
    forward x t (fun i => (σ i).value x) = fun i => (run t σ i).value x := by
  induction t generalizing σ with
  | nil => rfl
  | cons u t ih => rw [forward,refreshed,ih,run]

variable [Fintype R] [Fintype P]

lemma incr_pair (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) (i : R) (w : ℝ) :
    pair σ x f g (s.incr i w) = pair σ x f g s + w*signal x f g (σ i) := by
  simp only [pair,Sens.incr,add_mul,sum_add_distrib,pulse,ite_mul,zero_mul,one_mul,
    Fintype.sum_ite_eq];ring

lemma emit_pair (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) (p : P) (u v : ℝ) :
    pair σ x f g (s.emit p u v) = pair σ x f g s + u*f p + v*g p := by
  simp only [pair,Sens.emit,add_mul,sum_add_distrib,pulse,ite_mul,zero_mul,one_mul,
    Fintype.sum_ite_eq];ring

lemma clear_pair (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) (i : R) (C : Circuit P) :
    pair (Function.update σ i C) x f g s =
      pair σ x f g (s.clear i) + s.reg i*signal x f g C := by
  have a (j : R) :
      s.reg j * signal x f g (Function.update σ i C j) =
      (s.clear i).reg j * signal x f g (σ j) +
        (if i = j then s.reg i*signal x f g C else 0) := by
    by_cases h : j = i
    · simp [h,Sens.clear]
    simp [Function.update_of_ne h,Sens.clear,Ne.symm h]
  simp only [pair,a,sum_add_distrib,Fintype.sum_ite_eq,Sens.clear];ring

lemma gate_pull (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) (w : ℝ) (u : Gate P R) :
    pair σ x f g (u.pull x (fun i => (σ i).value x) s w) =
      pair σ x f g s + w*signal x f g (u.read σ) := by
  cases u <;> simp only [Gate.pull,Gate.read,signal,emit_pair,incr_pair] <;> ring

/-- `thm:reverse` A reverse pass preserves the sensitivity pairing for any tape, including shared registers. -/
theorem Proof.pullback {P R : Type} [Fintype R] [Fintype P] (t : Tape P R)
    (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) :
    pair σ x f g (backward x t (fun i => (σ i).value x) s) =
      pair (run t σ) x f g s := by
  induction t generalizing σ with
  | nil => rfl
  | cons u t ih =>
    simp only [backward,refreshed,gate_pull,← clear_pair,ih,run]

lemma sweep_signal (x f g : P → ℝ) (t : Tape P R) (i : R) :
    ∑ j, ((sweep t x i).success j * f j + (sweep t x i).failure j * g j) =
      signal x f g (result t i) := by
  have l := Proof.pullback t (fun _ => .num 0) x f g (.seed i)
  simp only [pair,signal,mul_zero,sum_const_zero,zero_add,Circuit.value,Nat.cast_zero] at l
  change _ = _ at l
  rw [show sweep t x i = backward x t (fun _ => 0) (Sens.seed i) by rfl]
  rw [l]
  simp [Sens.seed,pulse,ite_mul,result]

/-- `thm:sweep` Forward evaluation and one reverse pass give the likelihood and both counts for every coordinate. -/
theorem Proof.all_counts {P R : Type} [Fintype R] [Fintype P] (t : Tape P R) (x : P → ℝ)
    (i : R) :
    forward x t (fun _ => 0) i = (result t i).value x ∧
    (sweep t x i).success = heads (result t i) x ∧
    (sweep t x i).failure = tails (result t i) x := by
  constructor
  · simpa [Circuit.value,result] using congrFun (computed x (fun _ => .num 0) t) i
  constructor
  · funext p
    simpa [heads,pulse,mul_ite] using sweep_signal x (pulse p) (fun _ => 0) t i
  funext p
  simpa [tails,pulse,mul_ite] using sweep_signal x (fun _ => 0) (pulse p) t i

end
end WholeGeneML
