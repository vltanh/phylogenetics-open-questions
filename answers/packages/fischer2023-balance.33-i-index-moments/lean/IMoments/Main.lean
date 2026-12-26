module
public import IMoments.Root
public noncomputable section
namespace IMoments
open Filter Topology
open scoped BigOperators

theorem five_yule : moment .yule false true 5 1 = 5/12 ∧
    moment .yule true true 5 1 = 3/8 := by
  constructor <;>
    norm_num [moment, average, total, allTrees, Fin.univ_succ,
      Tree.stat, Tree.score, Tree.eligible, Tree.size, Tree.weight, branchWeight, toll, Nat.choose]

theorem root_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 4 ≤ n) :
    average M n (fun t => (rootScore c t)^r) = rootMoment M c n r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  rw [average_fork, rootMoment]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := Finset.mem_Ico.mp hi
  apply congrArg (split M (k+2) i * ·)
  calc
    _ = average M i (fun _ => (toll c i (k+2-i)) ^ r) := by
      apply average_congr
      intro l hl
      trans average M (k+2-i) (fun _ => (toll c i (k+2-i)) ^ r)
      · apply average_congr
        intro u hu
        rw [rootScore, size_of_mem_allTrees hl, size_of_mem_allTrees hu]
      · exact average_const M _ (by omega) _
    _ = _ := average_const M _ (by omega) _

private theorem marked_eval (M : Model) (c : Bool) (n r : ℕ) (x : ℝ) :
    (marked M c n r).eval x =
      average M n (fun t => t.score c ^ r * x ^ t.eligible) := by
  simp [marked, average_as_mass, Polynomial.eval_finsetSum, mass, mul_assoc]

private def pairAverage (M : Model) (i j : ℕ) (f : Tree → Tree → ℝ) : ℝ :=
  average M i (fun l => average M j (f l))

private theorem pairAverage_congr (M : Model) (i j : ℕ) {f g : Tree → Tree → ℝ}
    (h : ∀ l ∈ allTrees i, ∀ r ∈ allTrees j, f l r = g l r) :
    pairAverage M i j f = pairAverage M i j g := by
  apply average_congr
  intro l hl
  exact average_congr M j (h l hl)

private theorem pairAverage_add (M : Model) (i j : ℕ) (f g : Tree → Tree → ℝ) :
    pairAverage M i j (fun l r => f l r + g l r) =
      pairAverage M i j f + pairAverage M i j g := by
  simp only [pairAverage, average_add]

private theorem pairAverage_scale (M : Model) (i j : ℕ) (a : ℝ) (f : Tree → Tree → ℝ) :
    pairAverage M i j (fun l r => a * f l r) = a * pairAverage M i j f := by
  simp only [pairAverage, average_mul]

private theorem pairAverage_product (M : Model) (i j : ℕ) (f g : Tree → ℝ) :
    pairAverage M i j (fun l r => f l * g r) = average M i f * average M j g := by
  unfold pairAverage
  simp only [average_mul]
  simp_rw [mul_comm (f _), average_mul]
  ring

private theorem marked_branch_eval (M : Model) (c : Bool) (n i r : ℕ)
    (hi : i ∈ Finset.Ico 1 n) (hr : r ≤ 2) (x : ℝ) :
    pairAverage M i (n-i) (fun l u => (l.fork u).score c ^ r * x ^ (l.fork u).eligible) =
      x ^ (if 4 ≤ n then 1 else 0 : ℕ) * (combine M c n i r).eval x := by
  have hbound := Finset.mem_Ico.mp hi
  let a (p : ℕ) (w : Tree) := w.score c ^ p * x ^ w.eligible
  let tollValue := toll c i (n-i)
  let rootMark := x ^ (if 4 ≤ n then 1 else 0 : ℕ)
  calc
    _ = pairAverage M i (n-i) (fun l u =>
          rootMark * ((l.score c + u.score c + tollValue) ^ r *
            (x ^ l.eligible * x ^ u.eligible))) := by
      apply pairAverage_congr
      intro l hl u hu
      have hl' := size_of_mem_allTrees hl
      have hu' := size_of_mem_allTrees hu
      have hsum : i+(n-i) = n := by omega
      simp only [Tree.score, Tree.eligible, hl', hu', hsum, pow_add, tollValue, rootMark]
      ring
    _ = _ := by
      rw [pairAverage_scale]
      apply congrArg (rootMark * ·)
      interval_cases r
      · have hfun (l u : Tree) :
            (l.score c + u.score c + tollValue) ^ 0 * (x ^ l.eligible * x ^ u.eligible) =
              a 0 l * a 0 u := by simp [a]
        simp_rw [hfun, pairAverage_product]
        simp [combine, marked_eval, a]
      · have hfun (l u : Tree) :
            (l.score c + u.score c + tollValue) ^ 1 * (x ^ l.eligible * x ^ u.eligible) =
              a 1 l * a 0 u + a 0 l * a 1 u + tollValue * (a 0 l * a 0 u) := by
          simp [a]
          ring
        simp only [hfun, pairAverage_add, pairAverage_scale, pairAverage_product]
        simp [combine, marked_eval, a, tollValue, mul_assoc]
      · have hfun (l u : Tree) :
            (l.score c + u.score c + tollValue) ^ 2 * (x ^ l.eligible * x ^ u.eligible) =
              a 2 l * a 0 u + a 0 l * a 2 u + 2 * (a 1 l * a 1 u) +
                (2 * tollValue) * (a 1 l * a 0 u + a 0 l * a 1 u) +
                tollValue ^ 2 * (a 0 l * a 0 u) := by
          simp [a]
          ring
        simp only [hfun, pairAverage_add, pairAverage_scale, pairAverage_product]
        simp [combine, marked_eval, a, tollValue, mul_assoc]

theorem marked_recursion (M : Model) (c : Bool) (n r : ℕ) (hn : 2 ≤ n) (hr : r ≤ 2) :
    marked M c n r = Polynomial.X^(if 4≤n then 1 else 0) *
      ∑ i ∈ Finset.Ico 1 n, Polynomial.C (split M n i) * combine M c n i r := by
  apply Polynomial.funext
  intro x
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  rw [marked_eval, average_fork]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change split M (k+2) i * pairAverage M i (k+2-i) _ = _
  rw [marked_branch_eval M c (k+2) i r hi hr]
  ring

theorem total_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 1 ≤ n) (hr : r=1 ∨ r=2) :
    moment M c false n r = (marked M c n r).eval 1 := by
  simp [moment, average, marked, Tree.stat, Polynomial.eval_finsetSum, Finset.sum_div,
    div_mul_eq_mul_div]

private theorem Tree.eligible_lt_size (t : Tree) : t.eligible < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    simp only [Tree.eligible, Tree.size]
    split <;> omega

theorem mean_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 1 ≤ n) (hr : r=1 ∨ r=2) :
    moment M c true n r = ∑ k ∈ Finset.Icc 1 n, (marked M c n r).coeff k/(k : ℝ)^r := by
  unfold moment marked
  rw [average_as_mass]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Finset.sum_div, Finset.sum_comm (s := Finset.Icc 1 n), mul_ite, mul_one, mul_zero,
    ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_Icc]
  apply Finset.sum_congr rfl
  intro t ht
  have hb : t.eligible ≤ n := by
    have h := t.eligible_lt_size
    rw [size_of_mem_allTrees ht] at h
    omega
  by_cases h : t.eligible = 0
  · simp [Tree.stat, h, show r ≠ 0 by omega]
  · simp [Tree.stat, mass, div_pow, hb, show 1 ≤ t.eligible by omega, mul_div_assoc]

theorem eligible_lower_bound (t : Tree) : t.size ≤ 3*(t.eligible+1) := by
  induction t with
  | leaf => decide
  | fork l r ihl ihr =>
    simp only [Tree.size, Tree.eligible]
    split <;> omega

private def correctedTotal (n : ℕ) := moment .yule true false n 1

private theorem corrected_total_rec (n : ℕ) (hn : 4 ≤ n) :
    ((n-1 : ℕ) : ℝ) * correctedTotal n =
      2 * (∑ i ∈ Finset.Ico 1 n, correctedTotal i) + ((n-1 : ℕ) : ℝ)/2 := by
  unfold correctedTotal moment
  simp only [pow_one, Tree.stat, Bool.false_eq_true, ite_false]
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [average_fork]
  have hs (i : ℕ) (hi : i ∈ Finset.Ico 1 (k+2)) :
      pairAverage .yule i (k+2-i) (fun l r => (l.fork r).score true) =
      average .yule i (Tree.score true) +
        average .yule (k+2-i) (Tree.score true) + toll true i (k+2-i) := by
    have hb := Finset.mem_Ico.mp hi
    have hterm (l : Tree) (hl : l ∈ allTrees i) (r : Tree) (hr : r ∈ allTrees (k+2-i)) :
        (l.fork r).score true = l.score true + r.score true + toll true i (k+2-i) := by
      rw [Tree.score, size_of_mem_allTrees hl, size_of_mem_allTrees hr]
    rw [pairAverage_congr .yule i (k+2-i) hterm]
    simp only [pairAverage, average_add, average_const .yule (k+2-i) (by omega),
      average_const .yule i (by omega)]
  change _ * (∑ i ∈ Finset.Ico 1 (k+2), split .yule (k+2) i *
    pairAverage .yule i (k+2-i) (fun l r => (l.fork r).score true)) = _
  rw [Finset.sum_congr rfl (fun i hi => congrArg (split .yule (k+2) i * ·) (hs i hi))]
  have hroot : (1 / (((k+2)-1 : ℕ) : ℝ)) *
      (∑ i ∈ Finset.Ico 1 (k+2), toll true i (k+2-i)) = 1/2 := by
    simpa only [rootMoment, split, pow_one, Finset.mul_sum] using corrected_yule_root (k+2) hn
  have hreflect : (∑ i ∈ Finset.Ico 1 (k+2), average .yule (k+2-i) (Tree.score true)) =
      ∑ i ∈ Finset.Ico 1 (k+2), average .yule i (Tree.score true) := by
    apply Finset.sum_bij (fun i _ => k+2-i)
    · intro i hi
      have hb := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i hi j hj eq
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      omega
    · intro i hi
      have hb := Finset.mem_Ico.mp hi
      exact ⟨k+2-i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intros
      rfl
  simp only [split, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    hroot, hreflect]
  have hne : (((k+2)-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k+2-1 ≠ 0 by omega)
  field_simp [hne]
  ring

theorem corrected_yule_total (n : ℕ) (hn : 4 ≤ n) :
    moment .yule true false n 1 = (n : ℝ)/4-1/2 := by
  change correctedTotal n = (n : ℝ)/4-1/2
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=4
    · subst n
      norm_num [correctedTotal, moment, average, total, allTrees, Fin.univ_succ,
        Tree.stat, Tree.score, Tree.eligible, Tree.size, Tree.weight, branchWeight, toll, Nat.choose]
    · have hprev : 4 ≤ n-1 := by omega
      have hrec := corrected_total_rec n hn
      have hrecPrev := corrected_total_rec (n-1) hprev
      have hfirst := ih (n-1) (by omega) hprev
      have hadd : (n-1)+1 = n := by omega
      rw [← Finset.sum_Ico_consecutive _ (show 1≤n-1 by omega) (show n-1≤n by omega)] at hrec
      rw [show Finset.Ico (n-1) n = {n-1} by
        conv_lhs => rw [← hadd]
        simp] at hrec
      simp only [Finset.sum_singleton] at hrec
      simp only [Nat.cast_sub (show 1≤n by omega), Nat.cast_sub (show 1≤n-1 by omega),
        Nat.cast_one] at hrec hrecPrev hfirst
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have heq : ((n : ℝ)-1) * correctedTotal n = ((n : ℝ)-1) * ((n : ℝ)/4-1/2) := by
        rw [hfirst] at hrec hrecPrev
        linarith only [hrec, hrecPrev]
      exact mul_left_cancel₀ (by linarith : (n : ℝ)-1 ≠ 0) heq

end IMoments
