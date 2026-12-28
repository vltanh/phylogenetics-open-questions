module

public import LinkedNetwork.Trace
public import LinkedNetwork.Absorb
public import LinkedNetwork.Poisson

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b : ℕ} {S : State n} {i : Fin n}

lemma one_mark (D : Scheme n b) (f : Place → Prop) (e : Event n b)
    (hi : S.live i) :
    ((event D f e S).live i = (proposalMark D f S e i).isNone) ∧
    ((event D f e S).bases i = (proposalMark D f S e i).getD (S.bases i)) := by
  rcases e with _ | (⟨j,k⟩ | (⟨j,g⟩ | ⟨j,a⟩))
  · exact ⟨hi, rfl⟩
  · simp only [event,proposalMark]
    split <;> exact ⟨hi,rfl⟩
  · simp only [event,proposalMark]
    split <;> exact ⟨hi,rfl⟩
  · simp only [event,proposalMark,← and_assoc]
    split
    · rename_i h
      simp only [fill,hi,true_and,h]
      split <;> simp_all
    · rename_i h
      simp [h, hi]

lemma inactive (D : Scheme n b) (f : Place → Prop) (A : List (Event n b))
    (hi : S.live i = false) :
    (proposalList D f A S).live i = false ∧ (proposalList D f A S).bases i = S.bases i := by
  induction A generalizing S with
  | nil => exact ⟨hi,rfl⟩
  | cons e A ih =>
    obtain ⟨h,r⟩ := Proof.final_base D S f e i hi
    exact ⟨(ih h).1,(ih h).2.trans r⟩

/-- `lem:marks` A pending base uses exactly the first accepted refresh on its backward path. -/
theorem Proof.first_mark {n b : ℕ} (D : Scheme n b) (f : Place → Prop) (i : Fin n)
    (A : List (Event n b)) (S : State n) (hi : S.live i) :
    (proposalList D f A S).live i = (firstMark D f i A S).isNone ∧
    (proposalList D f A S).bases i = (firstMark D f i A S).getD (S.bases i) := by
  induction A generalizing S with
  | nil => exact ⟨hi,rfl⟩
  | cons e A ih =>
    obtain ⟨h,g⟩ := one_mark D f e hi
    rw [firstMark]
    cases t : proposalMark D f S e i with
    | none =>
      rw [t] at h g
      change (event D f e S).bases i = S.bases i at g
      rw [Option.none_or,← g]
      exact ih _ h
    | some a =>
      rw [t] at h g
      rw [Option.some_or]
      obtain ⟨u,z⟩ := inactive D f A h
      exact ⟨u,z.trans g⟩

/-- `lem:jc` Poisson averaging of independent uniform refreshes gives the Jukes and Cantor kernel. -/
theorem Proof.jukes_cantor (x h : ℝ) (a c : Letter) :
    HasSum (fun k => coeff x k / Real.exp x * discrete h k a c) (jc (x*h) a c) := by
  have u := (exp_sum x).div_const (Real.exp x)
  rw [div_self (Real.exp_pos _).ne'] at u
  have v := (exp_sum (x*(1-h))).div_const (Real.exp x)
  rw [← Real.exp_sub,show x*(1-h)-x = -(x*h) by ring] at v
  have z := (u.sub v).div_const 4
  unfold jc
  by_cases e : a = c
  · rw [ite_eq_left e]
    refine (v.add z).congr_fun fun k => ?_
    simp only [discrete, e, ite_true, coeff,mul_pow]
    ring
  · rw [ite_eq_right e,zero_add]
    refine z.congr_fun fun k => ?_
    simp only [discrete, e, ite_false, coeff,mul_pow]
    ring

end
end LinkedNetwork
