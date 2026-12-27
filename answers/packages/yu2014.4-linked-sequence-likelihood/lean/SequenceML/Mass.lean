module

public import SequenceML.Compress

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


lemma zero_hazard (c : Clock) (F : Forest n) :
    hazard c (0 : Alignment n s) F = c.D * count F := by
  have h : ∀ b, degree (0 : Alignment n s) b = 0 := by simp [degree,mismatch,freq]
  simp [hazard,spent,show degree (0 : Alignment n s) = fun _ => 0 from funext h]

lemma event_sum {R A : Type} [Semiring R] (l : List A) (V : A → R) (w : R)
    (h : ∀ x ∈ l, V x = w) : (l.map V).sum = l.length * w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [h a (by simp),ih (fun x e => h x (by simp [e])),add_mul,add_comm]

lemma root_total (c : Clock) (k : ℕ) (F : Forest n) :
    rootFactor c (0 : Alignment n s) k F = 1 := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [rootFactor]
    split
    · rfl
    next h =>
      simp only [ih,mul_one,zero_hazard]
      rw [event_sum _ _ _ (fun _ _ => rfl),(Proof.merger_bound (0 : Alignment n s) F).1,
        Nat.cast_mul]
      have a : (c.D:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt c.pos)
      have b : (count F:ℚ) ≠ 0 := by exact_mod_cast h
      field_simp

lemma no_event (F : Forest n) (h : count F = 0) : mergers F = [] :=
  List.length_eq_zero_iff.mp ((Proof.merger_bound (0 : Alignment n 0) F).1.trans h)

lemma single_count (F : Forest n) (h : F.length ≤ 1) : count F = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

lemma finite_total (c : Clock) (x : P → ℝ) (B : Forest n → Poly P) (a : ∀ F, evaluate x (B F) = 1)
    (k : ℕ) (F : Forest n) (t : ℝ) (h : F.length ≤ k+1) :
    value x (expandEdge c (0 : Alignment n s) B k F) (Real.exp (-t/c.D)) = 1 := by
  induction k generalizing F t with
  | zero => simp [expandEdge,value,a,zero_hazard,single_count _ h]
  | succ k ih =>
    by_cases g : count F = 0
    · simp [expandEdge,value,no_event F g,a,zero_hazard,g]
    let r : Alignment n s := 0
    let A := hazard c r F
    have b : 0 < A := by
      dsimp [A,r]
      rw [zero_hazard]
      exact Nat.mul_pos c.pos (Nat.pos_of_ne_zero g)
    have u (G) (m : G ∈ mergers F) :
        value x (liftTerms c.D A (expandEdge c r B k G)) (Real.exp (-t/c.D)) =
        (c.D:ℝ)/A * (1 - Real.exp (-t/c.D)^A) := by
      rw [←Proof.integrate_spectrum _ _ _ _ _ _ c.pos (Proof.hazard_drop c r F G m)
        (Proof.spectrum_bound c r B k G)]
      have d : G.length ≤ k+1 := by
        have e := ((Proof.merger_bound r F).2 G m).1
        omega
      have j := Proof.integrate_power c.D A 0 t c.pos b
      simp only [Nat.cast_zero,pow_zero,mul_one,sub_zero] at j
      simpa only [r,ih G _ d,mul_one] using j
    rw [expandEdge,value_cons,value_flat,event_sum _ _ _ u,(Proof.merger_bound r F).1,a]
    have p : (c.D:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt c.pos
    have w : (count F:ℝ) ≠ 0 := by exact_mod_cast g
    simp only [A,r,zero_hazard,Nat.cast_mul]
    field_simp
    ring

lemma route_total (x : P → ℝ) (V : Forest n → Forest n → Poly P)
    (h : ∀ F G, evaluate x (V F G) = 1) (g : Poly P) (E F G : Forest n) :
    evaluate x (route g V E F G) = 1 := by
  induction E generalizing F G with
  | nil => exact h _ _
  | cons b t ih => rw [route,map_add,map_mul,map_mul,map_sub,map_one,ih,ih];ring

lemma send_total (d : Design v P) (w : Settings v) (x : P → ℝ) (e : Encoded d w x)
    (i : Fin v) (p : Vertex v) (B : Table n s v P) (b : ∀ H, evaluate x (B 0 H) = 1)
    (F : Forest n) (H : State n v) : evaluate x (sendPoly d i p B F 0 H) = 1 := by
  rw [sendPoly,value_through,e.1]
  exact finite_total (s := s) _ _ _ (fun _ => b _) _ _ _ (by omega)

lemma fold_total (N : Network v) (d : Design v P) (w : Settings v)
    (x : P → ℝ) (e : Encoded d w x) (l : List (Fin v)) (H : State n v) :
    evaluate x (l.foldr (stepPoly N d) (unitTable d) (0 : Alignment n s) H) = 1 := by
  induction l generalizing H with
  | nil => simp [unitTable,root_total]
  | cons i l ih =>
    rw [List.foldr_cons,stepPoly]
    cases N.parents i with
    | single p => exact send_total d w x e i p _ ih _ _
    | pair p q =>
      exact route_total x _ (fun L M =>
        send_total d w x e i p _ (send_total d w x e i q _ ih M) L _) _ _ _ _

lemma total_amplitude (r : Alignment n s) : ∑ o, linearWeight o r = if r = 0 then 1 else 0 := by
  have z : ∑ x, phase r x = if r = 0 then (4^s:ℚ)^n else 0 := by
    have e (y : Alignment n s) : phase y 0 = 1 := by
      simp [phase,chars_symm _ 0,chars_zero]
    have b (x) : phase x r = phase r x := prod_congr rfl (fun _ _ => chars_symm _ _)
    simpa only [b,e,mul_one] using phase_orthogonal r 0
  by_cases u : ∑ i, r i = 0
  · simp only [linearWeight,u,ite_true,← sum_div,z]
    split <;> simp
  have w : r ≠ 0 := fun e => u (by simp [e])
  simp [linearWeight,u,w]

/-- `thm:mass` For any encoded instance the integrated alignment probabilities have total mass one. -/
theorem Proof.normalization {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (e : Encoded d w x) (atNode : Fin n → Vertex v) :
    ∑ o : Alignment n s, likelihood N d w atNode o = 1 := by
  simp_rw [Proof.alignment_polynomial _ _ _ _ e]
  rw [← map_sum]
  simp only [polynomial,fold_scale rfl]
  rw [sum_comm]
  simp only [←sum_mul,← map_sum,total_amplitude,apply_ite MvPolynomial.C,
    map_one,map_zero,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact fold_total (s := s) N d w x e _ _

end
end SequenceML
