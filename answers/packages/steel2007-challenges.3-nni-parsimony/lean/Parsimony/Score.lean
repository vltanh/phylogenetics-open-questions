module
public import Parsimony.Message
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

def gain (a b c d : Fitch) := quartet a c b d - quartet a b c d

def atom (i : Bool) (x : Fitch) : ℝ := if x = single i then 1 else 0

abbrev Test := Fitch → Fitch → Fitch → Fitch → ℝ

def pat (i j k l : Bool) : Test :=
  fun a b c d => atom i a * (atom j b * (atom k c * atom l d))

def joint (v : EdgeView) (r : Bool) (f : Test) :=
  E (outcome v.a false) fun a => E (outcome v.b false) fun b =>
    E (outcome v.c r) fun c => E (outcome v.d r) fun d => f a b c d

theorem joint_add (v : EdgeView) (r : Bool) (f g : Test) :
    joint v r (fun a b c d => f a b c d + g a b c d) = joint v r f + joint v r g := by
  simp only [joint, E_add]

theorem joint_mul (v : EdgeView) (r : Bool) (c : ℝ) (f : Test) :
    joint v r (fun a b x d => c * f a b x d) = c * joint v r f := by
  simp only [joint, E_mul]

theorem E_const (t : Fringe) (r : Bool) (c : ℝ) :
    E (outcome t r) (fun _ => c) = c := by
  rw [E_out]
  unfold correct present
  ring

theorem E_right (t : Fringe) (r : Bool) (f : Fitch → ℝ) (c : ℝ) :
    E (outcome t r) (fun x => f x * c) = E (outcome t r) f * c := by
  simp only [E_out]
  ring

def prob (t : Fringe) (r i : Bool) := if i = r then correct t else wrong t

theorem E_atom (t : Fringe) (r i : Bool) : E (outcome t r) (atom i) = prob t r i := by
  cases r <;> cases i <;> simp [E_out,atom,prob,single]

theorem joint_pat (v : EdgeView) (r i j k l : Bool) :
    joint v r (pat i j k l) = prob v.a false i * (prob v.b false j *
      (prob v.c r k * prob v.d r l)) := by
  simp only [joint,pat,E_mul,E_right,E_atom]

set_option maxHeartbeats 1000000 in
theorem cases_gain (f : ℤ → ℝ) :
    (fun a b c d => f (gain a b c d)) = fun a b c d =>
      f 0 + (f 1 - f 0) * (pat false false true true a b c d + pat true true false false a b c d) +
      (f (-1) - f 0) * (pat false true false true a b c d + pat true false true false a b c d) := by
  funext a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [gain,quartet,added,combine,pat,atom,single]

def win (v : EdgeView) (r : Bool) :=
  joint v r (pat false false true true) + joint v r (pat true true false false)

def loss (v : EdgeView) (r : Bool) :=
  joint v r (pat false true false true) + joint v r (pat true false true false)

def wins (v : EdgeView) := win v false * (1-v.q) + win v true * v.q
def losses (v : EdgeView) := loss v false * (1-v.q) + loss v true * v.q

theorem joint_gain (v : EdgeView) (r : Bool) (f : ℤ → ℝ) :
    joint v r (fun a b c d => f (gain a b c d)) =
      f 0 + (f 1 - f 0) * win v r + (f (-1) - f 0) * loss v r := by
  rw [cases_gain]
  have hc : joint v r (fun _ _ _ _ => f 0) = f 0 := by simp only [joint,E_const]
  simp only [joint_add, joint_mul, hc, win, loss]

theorem E_site (v : EdgeView) (f : ℤ → ℝ) :
    E (site v) f = f 0 + (f 1 - f 0) * wins v + (f (-1) - f 0) * losses v := by
  have h : E (site v) f = E (flip v.q false) fun r =>
      joint v r (fun a b c d => f (gain a b c d)) := by
    have map (a b c : Fitch) (xs : Law Fitch) :
        E (xs.map fun d => (quartet a c b d.1 - quartet a b c d.1,d.2)) f =
          E xs (fun d => f (gain a b c d)) := E_map xs (gain a b c) f
    simp only [site,E_bind,map,joint]
  rw [h,E_flip]
  simp only [joint_gain,wins,losses,Bool.not_false]
  ring

theorem mean_eq (v : EdgeView) : meanGap v = wins v - losses v := by
  change E (site v) (fun x => (x : ℝ)) = _
  rw [E_site]
  push_cast
  ring

theorem bias_eq (t : Fringe) (h : 0 < present t) :
    present t * bias t = delta t := by
  unfold bias delta
  field_simp

def bracket (h a b c d : ℝ) := a*b+c*d-h*(a*c+b*d)

set_option maxHeartbeats 800000 in
theorem formula (v : EdgeView)
    (hs : 0 < present v.a ∧ 0 < present v.b ∧ 0 < present v.c ∧ 0 < present v.d) :
    meanGap v = present v.a * present v.b * present v.c * present v.d / 4 *
      bracket (1 - 2*v.q) (bias v.a) (bias v.b) (bias v.c) (bias v.d) := by
  symm
  calc
    _ = ((present v.a * bias v.a) * (present v.b * bias v.b) * present v.c * present v.d +
          (present v.c * bias v.c) * (present v.d * bias v.d) * present v.a * present v.b -
          (1-2*v.q) * ((present v.a * bias v.a) * (present v.c * bias v.c) * present v.b * present v.d +
          (present v.b * bias v.b) * (present v.d * bias v.d) * present v.a * present v.c))/4 := by
        unfold bracket
        ring
    _ = meanGap v := by
        rw [bias_eq _ hs.1, bias_eq _ hs.2.1, bias_eq _ hs.2.2.1, bias_eq _ hs.2.2.2, mean_eq]
        simp [wins, losses, win, loss, joint_pat, prob, correct, delta]
        ring

theorem sign_probs {v : EdgeView} (h : bounded v 0 (1/2)) :
    0 ≤ wins v ∧ 0 ≤ losses v ∧ wins v + losses v ≤ 1 := by
  have q (i : ℤ) := pos_site h (fun d => if d = i then 1 else 0)
    (fun d => by split <;> norm_num)
  have a := q 1
  have b := q (-1)
  have c := q 0
  norm_num [E_site] at a b c
  exact ⟨a,b,by linarith⟩

end Parsimony
