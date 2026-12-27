module

public import WholeGeneML.Mergers
public import WholeGeneML.Integrate

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {P : Type}

lemma sum_value (x : P → ℝ) (L : List (Circuit P)) :
    (addAll L).value x = (L.map (Circuit.value x)).sum := by
  induction L with
  | nil => simp [addAll,Circuit.value]
  | cons _ _ ih => simp [addAll,Circuit.value,ih]

lemma mix_empty (d : ℕ) (a z : ℝ) : mix d (fun _ => 0) a z = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [mix,ih]

lemma mix_last (d : ℕ) (b : ℕ → ℝ) (a z : ℝ) (h : ∀ i < d, b i = 0) :
    mix d b a z = z^d * b d := by
  induction d generalizing b with
  | zero => simp [mix]
  | succ d ih =>
    rw [mix,mix_eq _ _ _ _ (fun _ => 0) (fun i t => h i (by omega)),mix_empty,
      ih (fun i => b (i+1)) (fun i t => h (i+1) (by omega)),pow_succ]
    ring

lemma mix_sum {A : Type} (L : List A) (b : A → ℕ → ℝ) (d : ℕ) (a z : ℝ) :
    mix d (fun j => (L.map fun G => b G j).sum) a z =
      (L.map fun G => mix d (b G) a z).sum := by
  induction L with
  | nil => simp [mix_empty]
  | cons u L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [mix_add,ih]

lemma curve_branch (x : P → ℝ) (B : Forest n → Circuit P) (F : Forest n) (k d : ℕ)
    (h : rate F = d+1) (z : ℝ) :
    (d+1:ℝ) * atPoint x d (curve B (k+1) F) z =
      ((mergers F).map fun G => atPoint x (rate G) (curve B k G) z).sum := by
  let C (G : Forest n) := liftMany (rate F-1-rate G) (rate G) (curve B k G)
  let b (G : Forest n) (j : ℕ) := (C G j).value x
  have u (j : ℕ) (r : j ≤ d) :
      (curve B (k+1) F j).value x =
        (d+1:ℝ)⁻¹ * ((mergers F).map fun G => b G j).sum := by
    rw [curve,ite_eq_right (show j ≠ rate F by omega),Circuit.value,sum_value,List.map_map,
      div_eq_inv_mul,h,Nat.cast_add_one]
    simp [b,C,h,Function.comp_def]
  unfold atPoint
  rw [mix_eq _ _ _ _ _ u,mix_scale,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (d+1:ℝ) ≠ 0),one_mul,mix_sum]
  apply congrArg List.sum
  refine List.map_congr_left fun G m => ?_
  change atPoint x d (C G) z = _
  have a := ((Proof.merger_count F).2 G m).2
  have v : rate G+(rate F-1-rate G) = d := by omega
  rw [←v,Proof.elevate]
  rfl

/-- `thm:root` In the ancestral population the waiting-time integral gives a uniform choice of first pair. -/
theorem Proof.root_value {P : Type} {n : ℕ} (x : P → ℝ) (T : Topology n)
    (k : ℕ) (F : Forest n) : ancestral T k F = (root T k F).value x := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [ancestral,root]
    by_cases h : rate F = 0
    · simp [h,Circuit.value]
    have a : -(rate F : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h)
    rw [ite_eq_right h,ite_eq_right h,Circuit.value,sum_value,List.map_map,
      MeasureTheory.integral_mul_const,integral_exp_mul_Ioi a]
    simp [ih, Function.comp_def,div_eq_inv_mul]

/-- `thm:edge` The continuation on a finite population is a positive Bernstein curve of degree the entrance rate. -/
theorem Proof.edge_value {P : Type} {n : ℕ} (x : P → ℝ) (V : Forest n → ℝ)
    (B : Forest n → Circuit P) (e : ∀ G, V G = (B G).value x)
    (k : ℕ) (F : Forest n) (t : ℝ) :
    finiteEdge V k F t = atPoint x (rate F) (curve B k F) (Real.exp (-t)) := by
  induction k generalizing F t with
  | zero =>
    have h (i : ℕ) (a : i < rate F) : (curve B 0 F i).value x = 0 := by
      simp [curve,ne_of_lt a,Circuit.value]
    rw [finiteEdge,atPoint,mix_last _ _ _ _ h,e F,curve,ite_eq_left rfl]
    rw [show -(rate F:ℝ)*t = rate F*(-t) by ring,Real.exp_natCast_mul]
  | succ k ih =>
    cases q : rate F with
    | zero =>
      have r := List.length_eq_zero_iff.mp ((Proof.merger_count F).1.trans q)
      simp [finiteEdge,q,r,atPoint,mix,curve,e F]
    | succ d =>
      have j (u : ℝ) :
          (d+1:ℝ) * mix d (fun v => (curve B (k+1) F v).value x)
            (1-Real.exp (-(t-u))) (Real.exp (-(t-u))) =
          ((mergers F).map fun G => finiteEdge V k G (t-u)).sum := by
        simp_rw [ih];exact curve_branch x B F k d q _
      have f : curve B (k+1) F (d+1) = B F := by rw [curve,ite_eq_left q.symm]
      rw [finiteEdge,atPoint,Proof.integrate, f, ←e F,q]
      simp only [j]

end
end WholeGeneML
