module

public import JointSupport.JC

@[expose] public section

namespace JointSupport
noncomputable section
variable {Ω S : Type*} [Fintype Ω] [Fintype S]

theorem edge_reorder (P : Kernel S) (xs ys : List S) (h : xs.Perm ys)
    (f : Multiset S → ℝ) :
    passEdge P xs f = passEdge P ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih =>
    simp only [passEdge]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih]
  | swap x y xs =>
    simp only [passEdge, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_left_comm]
    congr 3
    funext z
    rw [Multiset.cons_swap]
  | trans _ _ ih hj => exact (ih _).trans (hj _)

theorem last_mean (p : Law Ω) (n : ℕ) (f : RepSpace Ω (n+1) → ℝ) :
    mean (repeatLaw p (n+1)) f =
      ∑ x, p.mass x * mean (repeatLaw p n) (fun h => f (h, x)) := by
  change mean (productLaw (repeatLaw p n) p) _ = _
  simp only [mean, productLaw, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro h _
  ring

theorem edge_histogram (p : Law Ω) (X : Ω → S) (P : Kernel S) (n : ℕ)
    (f : RepSpace Ω n → Multiset S → ℝ) :
    mean (repeatLaw (extendLaw p X P) n)
      (fun h => f (historyPart n h) (repList Prod.snd n h)) =
    mean (repeatLaw p n)
      (fun h => passEdge P (repList X n h) (f h)) := by
  induction n with
  | zero =>
    have hz (x : RepSpace Ω 0) : x = PUnit.unit := by cases x; rfl
    simp [historyPart, repList, passEdge, hz]
  | succ n ih =>
    rw [last_mean, last_mean, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [extendLaw, historyPart, repList, passEdge]
    rw [mean_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mean_smul, ← mul_assoc]
    congr 1
    exact ih (fun h z => f (h, x) (b ::ₘ z))

theorem compressed_step {T : Type*} (p : Law Ω) (X : Ω → S) (P : Kernel S) (n : ℕ)
    (record : RepSpace Ω n → T) (parent : T → Multiset S)
    (run : (T → ℝ) → ℝ)
    (hp : ∀ h, parent (record h) = (repList X n h : Multiset S))
    (hr : ∀ g, run g = mean (repeatLaw p n) (fun h => g (record h)))
    (f : T → Multiset S → ℝ) :
    run (fun t => passEdge P (parent t).toList (f t)) =
    mean (repeatLaw (extendLaw p X P) n)
      (fun h => f (record (historyPart n h)) (repList Prod.snd n h)) := by
  rw [hr, edge_histogram p X P n (fun h => f (record h))]
  congr 1
  funext x
  apply edge_reorder
  exact Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList, hp])

theorem support_accuracy (p : Law Ω) (d : Ω → Bool) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (he : 0 < ε) :
    mean (repeatLaw p n) (repeatedAverage (hit d) n) = mean p (hit d) ∧
    mean (repeatLaw p n) (fun x =>
      if ε ≤ |repeatedAverage (hit d) n x - mean p (hit d)| then (1 : ℝ) else 0)
      ≤ 1 / (4 * n * ε^2) := by
  have hmean := iid_average_mean p (hit d) n hn
  refine ⟨hmean, ?_⟩
  let m := mean p (hit d)
  let q := repeatLaw p n
  let a := repeatedAverage (hit d) n
  have hv : mean q (fun x => (a x - m)^2) = (m - m*m) / n := by
    have h := iid_average_covariance p (hit d) (hit d) n hn
    rw [covariance_centered, hmean] at h
    have hh : (fun x => hit d x * hit d x) = hit d := by
      funext x
      unfold hit
      split <;> norm_num
    rw [covariance, hh] at h
    simpa only [mean, pow_two, mul_assoc, q, a, m] using h
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ (show 0 < ε^2 by positivity)).mp
  rw [← mean_smul]
  calc
    _ ≤ mean q (fun x => (a x - m)^2) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (q.nonneg x)
      change ε^2 * (if ε ≤ |a x - m| then (1 : ℝ) else 0) ≤ (a x - m)^2
      split
      · rename_i h
        rw [mul_one, ← sq_abs (a x - m)]
        exact pow_le_pow_left₀ he.le h 2
      · rw [mul_zero]
        exact sq_nonneg _
    _ = (m - m*m) / n := hv
    _ ≤ (1/4 : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hpos.le
      nlinarith [sq_nonneg (m-1/2)]
    _ = _ := by field_simp

end
end JointSupport
