module

public import SplitRecall.Defs

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}

noncomputable def avg (p f : A → ℝ) : ℝ := ∑ a, p a * f a

theorem validLaw.le_one (hp : validLaw p) (x : A) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun a _ => hp.1 a) (mem_univ x)).trans_eq hp.2

theorem avg_const (hp : validLaw p) (z : ℝ) : avg p (fun _ => z) = z := by
  rw [avg, ← sum_mul,hp.2,one_mul]

theorem avg_add (p f g : A → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_sub (p f g : A → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (p f : A → ℝ) (c : ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_swap (p : A → ℝ) (q : B → ℝ) (f : A → B → ℝ) :
    avg p (fun x => avg q (f x)) = avg q fun y => avg p fun x => f x y := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_le (hp : validLaw p) {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

theorem avg_bound (hp : validLaw p) {f : A → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    avg p f ≤ c := (avg_le hp h).trans_eq (avg_const hp _)

theorem avg_mix (u : I → ℝ) (K : I → A → ℝ) (f : A → ℝ) :
    avg (mix u K) f = avg u (fun x => avg (K x) f) := by
  simp only [avg,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem avg_equiv (e : B ≃ A) (p : A → ℝ) (f : A → ℝ) :
    avg (p ∘ e) (f ∘ e) = avg p f := by
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem avg_pair (p : A → ℝ) (q : B → ℝ) (f : A → ℝ) (g : B → ℝ) :
    avg (pairLaw p q) (fun z => f z.1 * g z.2) = avg p f * avg q g := by
  simp only [avg,Fintype.sum_prod_type,pairLaw,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem avg_product [DecidableEq I] (P F : I → A → ℝ) :
    avg (productLaw P) (fun y => ∏ i, F i (y i)) = ∏ i, avg (P i) (F i) := by
  simp only [avg,productLaw,Fintype.prod_sum,prod_mul_distrib]

theorem avg_coord [DecidableEq I] (K : I → A → ℝ) (h : ∀ i, validLaw (K i))
    (i : I) (f : A → ℝ) :
    avg (productLaw K) (fun y => f (y i)) = avg (K i) f := by
  let g (j : I) (x : A) := if j = i then f x else 1
  have e (y : I → A) : (∏ j, g j (y j)) = f (y i) := by simp [g]
  have u := avg_product K g
  simp_rw [e] at u
  rw [u,prod_eq_single i]
  · simp [g]
  · intro j _ ne; simp [g,ne,avg_const (h j)]
  · simp

theorem mix_valid (hu : validLaw u) (hk : ∀ i, validLaw (K i)) :
    validLaw (mix u K) := by
  refine ⟨fun a => sum_nonneg fun i _ => mul_nonneg (hu.1 i) ((hk i).1 a),?_⟩
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,fun i => (hk i).2,mul_one,hu.2]

theorem pair_valid {q : B → ℝ} (hp : validLaw p) (hq : validLaw q) :
    validLaw (pairLaw p q) := by
  refine ⟨fun z => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pairLaw,← mul_sum,hq.2,mul_one,hp.2]

theorem product_valid [DecidableEq I] (hk : ∀ i, validLaw (K i)) : validLaw (productLaw K) := by
  refine ⟨fun y => prod_nonneg fun i _ => (hk i).1 _,?_⟩
  simp only [productLaw,← Fintype.prod_sum,fun i => (hk i).2,prod_const_one]

theorem equiv_valid (e : B ≃ A) (hp : validLaw p) : validLaw (p ∘ e) :=
  ⟨fun _ => hp.1 _,(e.sum_comp p).trans hp.2⟩

theorem support_mix (hu : validLaw u) (hk : ∀ i, validLaw (K i))
    (hl : ∀ i, validLaw (L i)) (s : ∀ i, supportedBy (K i) (L i)) :
    supportedBy (mix u K) (mix u L) := by
  intro a h
  have k : ∃ i, 0 < u i * K i a := by
    by_contra! n
    exact h.not_ge (sum_nonpos fun i _ => n i)
  obtain ⟨i,gt⟩ := k
  have r := pos_of_mul_pos_left gt ((hk i).1 a)
  have v := pos_of_mul_pos_right gt (hu.1 i)
  exact lt_of_lt_of_le (mul_pos r (s i a v))
    (single_le_sum (f := fun j => u j * L j a)
      (fun j _ => mul_nonneg (hu.1 j) ((hl j).1 a)) (mem_univ i))

omit [Fintype A] [Fintype B] in
theorem support_equiv (e : B ≃ A) (s : supportedBy p q) :
    supportedBy (p ∘ e) (q ∘ e) := fun x => s (e x)

theorem support_product (hk : ∀ i, validLaw (K i))
    (s : ∀ i, supportedBy (K i) (L i)) :
    supportedBy (productLaw K) (productLaw L) := by
  intro z h
  refine prod_pos fun i _ => s i _ (lt_of_le_of_ne ((hk i).1 _) ?_)
  intro e
  exact h.ne' (prod_eq_zero (mem_univ i) e.symm)

theorem support_pair {f g : B → ℝ} (hp : validLaw p) (hf : validLaw f)
    (s : supportedBy p q) (t : supportedBy f g) :
    supportedBy (pairLaw p f) (pairLaw q g) := by
  intro z h
  exact mul_pos (s _ (pos_of_mul_pos_left h (hf.1 _)))
    (t _ (pos_of_mul_pos_right h (hp.1 _)))

theorem support_stationary {K' : A → B → ℝ} (hP : stationary pi P) (hk : ∀ x, validLaw (K' x)) :
    ∀ x, supportedBy (K' x) (mix pi K') := by
  intro x z h
  exact lt_of_lt_of_le (mul_pos (hP.2.2.1 x) h)
    (single_le_sum (f := fun j => pi j * K' j z)
      (fun j _ => mul_nonneg (hP.2.1.1 j) ((hk j).1 z)) (mem_univ x))

end SplitRecall
