module

public import WholeGeneML.Expansion

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]

lemma product_marginal (p : Slots S ℝ) (h : ∀ i, ∑ j, p i j = 1)
    (i : I) (f : S i → ℝ) :
    ∑ q : ∀ k, S k, (∏ k, p k (q k)) * f (q i) = ∑ j, p i j * f j := by
  let g (k : I) (j : S k) := if e : k = i then f (e ▸ j) else (1:ℝ)
  have a (q : ∀ k, S k) : ∏ k, g k (q k) = f (q i) := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    have b : ∏ k ∈ univ.erase i, g k (q k) = 1 :=
      prod_eq_one fun k e => by simp [g,(mem_erase.mp e).1]
    simp [b,g]
  have b (q : ∀ k, S k) :
      (∏ k, p k (q k)) * f (q i) = ∏ k, (p k (q k) * g k (q k)) := by
    rw [←a q,prod_mul_distrib]
  simp_rw [b]
  rw [← Fintype.prod_sum (fun k j => p k j * g k j),← prod_erase_mul _ _ (mem_univ i)]
  have u : ∏ k ∈ univ.erase i, ∑ j, p k j*g k j = 1 := by
    refine prod_eq_one fun k e => ?_
    simp [g,(mem_erase.mp e).1,h]
  rw [u];simp [g]

/-- `lem:boxes` Independent random choices of a slot realize any feasible duration array as a convex combination of corners. -/
theorem Proof.corner_weights {I : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (c : I → ℝ) (t : Slots S ℝ) (p : ∀ i, 0 < c i) (h : divides c t) :
    (∀ q, 0 ≤ mass c t q) ∧ (∑ q, mass c t q = 1) ∧
    ∀ i j, ∑ q, mass c t q * corner c q i j = t i j := by
  let b (i : I) (j : S i) := t i j / c i
  have g (i : I) : ∑ j, b i j = 1 := by
    simp only [b,← sum_div,h.2 i,div_self (p i).ne']
  refine ⟨fun q => prod_nonneg (fun i _ => div_nonneg (h.1 i _) (p i).le),?_,?_⟩
  · change ∑ q : ∀ k, S k, ∏ i, b i (q i) = 1
    rw [←Fintype.prod_sum b]
    simp [g]
  intro i j
  have e := product_marginal b g i (fun k => if j = k then c i else 0)
  rw [show (∑ l, b i l * if j = l then c i else 0) = t i j by
    simp [mul_ite,b,div_mul_cancel₀ _ (p i).ne']] at e
  exact e

lemma exposure_corners (c : I → ℝ) (t : Slots S ℝ) (p : ∀ i, 0 < c i) (h : divides c t)
    (r : Slots S ℕ) :
    ∑ q, mass c t q * (-exposure r (corner c q)) = -exposure r t := by
  have a := (Proof.corner_weights c t p h).2.2
  simp only [mul_neg,sum_neg_distrib,exposure,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_left_comm (mass c t _) (r i j:ℝ),←mul_sum,a i j]

lemma corner_sum (c : I → ℝ) (t : Slots S ℝ) (p : ∀ i, 0 < c i) (h : divides c t)
    (x : P → ℝ) (g : cube x) (L : List (Term S P)) :
    total L x t ≤ ∑ q, mass c t q * total L x (corner c q) := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    have b (u : Slots S ℝ) : total (a::L) x u = a.eval x u + total L x u := rfl
    simp only [b,mul_add,sum_add_distrib]
    refine add_le_add ?_ ih
    obtain ⟨u,v,_⟩ := Proof.corner_weights c t p h
    have w := convexOn_exp.map_sum_le (t := univ) (w := mass c t)
      (p := fun q => -exposure a.charge (corner c q))
      (fun q _ => u q) v (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul,exposure_corners c t p h] at w
    simp only [Term.eval,← mul_assoc,← sum_mul]
    exact mul_le_mul_of_nonneg_right w (nonneg _ x g)

/-- `thm:corner` One age corner weakly dominates each feasible dated fit in a fixed order cell. -/
theorem Proof.dated_corner {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] (d : Data S P)
    (c : I → ℝ) (t : Slots S ℝ) (p : ∀ i, 0 < c i) (h : divides c t)
    (x : P → ℝ) (g : cube x) :
    ∃ q : ∀ i, S i, divides c (corner c q) ∧ dated d x t ≤ dated d x (corner c q) := by
  obtain ⟨q,_,b⟩ := exists_max_image univ
    (fun q => total (joined d) x (corner c q)) univ_nonempty
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · intro i j
    unfold corner
    split
    · exact (p i).le
    exact le_rfl
  · intro i
    simp [corner]
  obtain ⟨u,v,_⟩ := Proof.corner_weights c t p h
  simp only [Proof.dated_value]
  refine (corner_sum _ _ p h _ g _).trans ?_
  calc
    _ ≤ ∑ r, mass c t r * total (joined d) x (corner c q) :=
      sum_le_sum fun r f => mul_le_mul_of_nonneg_left (b r f) (u r)
    _ = _ := by rw [← sum_mul,v,one_mul]

end
end WholeGeneML
