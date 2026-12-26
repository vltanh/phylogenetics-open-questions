module
public import BlockInformation.Moments

@[expose] public section
namespace BlockInformationProof
open scoped BigOperators
open BlockInformation Filter

variable {α : Type} [Fintype α] {p q : α → ℝ}

lemma first_uncentred (hp : ∑ x, p x = 1) (d : α → ℝ) (n : ℕ) :
    av (law p n) (tot d) = n * av p d := by
  induction n with
  | zero => simp [av,tot]
  | succ n ih =>
    rw [law_succ]
    simp only [tot_cons,av_add,av_const (mass hp n),ih,av_const hp]
    push_cast
    ring

lemma square_uncentred (hp : ∑ x, p x = 1) (d : α → ℝ) (n : ℕ) :
    av (law p n) (fun x => tot d x ^ 2) =
      n * av p (fun x => d x ^ 2) + (n : ℝ) * (n - 1 : ℝ) * (av p d)^2 := by
  induction n with
  | zero => simp [av,tot]
  | succ n ih =>
    rw [law_succ]
    simp only [tot_cons,add_sq,av_add,av_const (mass hp n),av_left,
      av_right,first_uncentred hp,ih,av_const hp]
    push_cast
    ring

private lemma weighted (w f g : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i * g i)^2 ≤
    av w (fun i => (f i)^2) * av w (fun i => (g i)^2) := by
  have aux (i) : Real.sqrt (w i) * f i * (Real.sqrt (w i) * g i) =
      w i * f i * g i := by
    rw [mul_mul_mul_comm,← sq, Real.sq_sqrt (hw i),← mul_assoc]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  simpa only [aux,mul_pow,Real.sq_sqrt (hw _),av] using h

private lemma log_diff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u - v ≤ u * (Real.log u - Real.log v) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne', le_sub_iff_add_le,le_div_iff₀ hu] at h
  nlinarith

lemma bias (h : ∀ i, 0 < p i) (k : ∀ i, 0 < q i) (d : α → ℝ)
    (anti : av q d = -av p d) :
    (2 * av p d)^2 ≤ av (p+q) (fun i => llr p q i ^ 2) * av (p+q) (fun i => d i ^ 2) := by
  have hw (i) : 0 ≤ (p+q) i := add_nonneg (h i).le (k i).le
  have e : 2 * av p d = ∑ i, (p i - q i) * d i := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    change _ = av p d - av q d
    rw [anti]
    ring
  have le : |2 * av p d| ≤ ∑ i, (p+q) i * |llr p q i| * |d i| := by
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]
    have f := log_diff (h i) (k i)
    have g := log_diff (k i) (h i)
    simp only [llr,Pi.add_apply]
    have a := abs_nonneg (Real.log (p i) - Real.log (q i))
    have b := le_abs_self (Real.log (p i) - Real.log (q i))
    have c := neg_le_abs (Real.log (p i) - Real.log (q i))
    constructor <;> nlinarith [h i,k i]
  have j := weighted (p+q) (fun i => |llr p q i|) (fun i => |d i|) hw
  simp only [sq_abs] at j
  simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) le 2).trans j

private lemma cell {u v s : ℝ} (hu : 0 < u) (hv : 0 < v) :
    max u v - (if 0 ≤ s then u else v) ≤
      (u+v)*|Real.log u - Real.log v - s| := by
  have a := abs_nonneg (Real.log u - Real.log v - s)
  have b := le_abs_self (Real.log u - Real.log v - s)
  have c := neg_le_abs (Real.log u - Real.log v - s)
  have e := log_diff hu hv
  have f := log_diff hv hu
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    split <;> nlinarith
  rw [max_eq_left h]
  split <;> nlinarith

lemma regret_square (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (h : ∀ i, 0 < p i) (k : ∀ i, 0 < q i) (s : α → ℝ) :
    2 * regret p q s ^ 2 ≤ av (p+q) (fun i => (llr p q i - s i)^2) := by
  let d (i : α) := llr p q i - s i
  have a : 0 ≤ regret p q s := by
    apply div_nonneg _ (by norm_num)
    refine Finset.sum_nonneg fun i _ => sub_nonneg.mpr ?_
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  have up : 2 * regret p q s ≤ ∑ i, (p+q) i * 1 * |d i| := by
    unfold regret
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply Finset.sum_le_sum
    intro i _
    simp only [mul_one]
    exact cell (h i) (k i)
  have j := weighted (p+q) (fun _ => 1) (fun i => |d i|) (fun i => add_nonneg (h i).le (k i).le)
  have w : av (p+q) (fun _ => 1^2) = 2 := by
    simp [av, Finset.sum_add_distrib,hp,hq]
    norm_num
  rw [w] at j
  simp only [sq_abs, d] at j
  nlinarith [(pow_le_pow_left₀ (by positivity) up 2).trans j]

omit [Fintype α] in
lemma llr_law (h : ∀ i, 0 < p i) (k : ∀ i, 0 < q i)
    (n : ℕ) (x : Fin n → α) :
    llr (law p n) (law q n) x = tot (llr p q) x := by
  simp only [llr,law,tot,Finset.sum_sub_distrib]
  rw [Real.log_prod (fun i _ => (h (x i)).ne'),Real.log_prod (fun i _ => (k (x i)).ne')]

lemma av_join (p q f : α → ℝ) : av (p+q) f = av p f + av q f := by
  simp [av,add_mul,Finset.sum_add_distrib]

/-- A symmetric binary experiment. A score with small squared discrepancy
    from the log likelihood ratio incurs little excess error in a product. -/
theorem product_regret {α : Type} [Fintype α] (p q s : α → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (h : ∀ i, 0 < p i) (k : ∀ i, 0 < q i)
    (swap : α ≃ α) (pq : ∀ i, p (swap i) = q i) (qp : ∀ i, q (swap i) = p i)
    (flip : ∀ i, s (swap i) = -s i) (n : ℕ) :
    let L := av (p+q) (fun i => llr p q i ^ 2)
    let D := av (p+q) (fun i => (llr p q i - s i)^2)
    4 * regret (law p n) (law q n) (tot s) ^ 2 ≤ (2 + n * L) * (n * D) := by
  intro L D
  let d (i : α) := llr p q i - s i
  have neg (i) : d (swap i) = -d i := by
    simp only [d,llr,pq,qp,flip]
    ring
  have anti : av q d = -av p d := by
    unfold av
    rw [← Equiv.sum_comp swap (fun x => q x * d x)]
    simp only [qp,neg,mul_neg,Finset.sum_neg_distrib]
  have le := bias h k d anti
  have up := regret_square (mass hp n) (mass hq n)
    (fun x => Finset.prod_pos fun i _ => h (x i))
    (fun x => Finset.prod_pos fun i _ => k (x i)) (tot s)
  have e (x : Fin n → α) : llr (law p n) (law q n) x - tot s x = tot d x := by
    rw [llr_law h k]
    simp [tot,d,Finset.sum_sub_distrib]
  simp only [e,av_join,square_uncentred hp,square_uncentred hq,anti,neg_sq] at up
  have dt : D = av p (fun x => d x ^ 2) + av q (fun x => d x ^ 2) := av_join _ _ _
  change (2 * av p d)^2 ≤ L * D at le
  have cap := mul_le_mul_of_nonneg_left le (sq_nonneg (n:ℝ))
  calc
    _ ≤ 2 * ((n:ℝ) * D + 2 * n * (n - 1 : ℝ) * (av p d)^2) := by rw [dt]; linarith
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (av p d))]

/-- Vanishing decision loss for triangular arrays of symmetric finite experiments. -/
theorem vanishing_regret (A : ℕ → Type) [∀ m, Fintype (A m)]
    (p q s : ∀ m, A m → ℝ) (B : ℕ → ℕ) (C : ℝ)
    (hp : ∀ m, ∑ i, p m i = 1) (hq : ∀ m, ∑ i, q m i = 1)
    (h : ∀ m i, 0 < p m i) (k : ∀ m i, 0 < q m i)
    (swap : ∀ m, A m ≃ A m)
    (pq : ∀ m i, p m (swap m i) = q m i) (qp : ∀ m i, q m (swap m i) = p m i)
    (flip : ∀ m i, s m (swap m i) = -s m i)
    (bounded : ∀ᶠ m in atTop, B m * av (p m + q m) (fun i => llr (p m) (q m) i ^ 2) ≤ C)
    (small : Tendsto (fun m => B m * av (p m + q m)
      (fun i => (llr (p m) (q m) i - s m i)^2)) atTop (nhds 0)) :
    Tendsto (fun m => regret (law (p m) (B m)) (law (q m) (B m)) (tot (s m)))
      atTop (nhds 0) := by
  have goal := ((small.const_mul (2+C)).div_const 4).sqrt
  rw [mul_zero,zero_div,Real.sqrt_zero] at goal
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ goal
  filter_upwards [bounded] with m hm
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  refine (product_regret _ _ _ (hp m) (hq m) (h m) (k m) (swap m) (pq m)
    (qp m) (flip m) (B m)).trans (mul_le_mul_of_nonneg_right (add_le_add_right hm _) ?_)
  apply mul_nonneg (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (h m i).le (k m i).le) (sq_nonneg _)

end BlockInformationProof
