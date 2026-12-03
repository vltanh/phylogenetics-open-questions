import SubdivisionClosure.Closure

namespace SubdivisionClosure

open Kernel

theorem subdividedMarginal_eq_joint {n : ℕ} (T : Tree n) (A : Kernel)
    (m : Fin n → ℕ) (ρ : Bool → ℝ) :
    subdividedMarginal T A m ρ = joint T (fun e => A.power (m e)) ρ := by
  induction T with
  | root => rfl
  | add T p ih =>
      funext h
      simp only [subdividedMarginal, joint, ih, pathSum_eq_power]

theorem joint_nonneg {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ)
    (hM : ∀ e, (M e).Stochastic) (hρ : RootLaw ρ) : ∀ h, 0 ≤ joint T M ρ h := by
  induction T with
  | root => intro h; exact hρ.1 h.2
  | @add n T p ih =>
      intro h
      exact mul_nonneg (ih (fun e => M e.castSucc) (fun e => hM e.castSucc) h.1)
        (entry_nonneg (hM (Fin.last n)) _ _)

theorem joint_sum {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ)
    (hM : ∀ e, (M e).Stochastic) (hρ : RootLaw ρ) : ∑ h, joint T M ρ h = 1 := by
  induction T with
  | root =>
      change (∑ h : PUnit × Bool, ρ h.2) = 1
      rw [Fintype.sum_prod_type]
      simpa using hρ.2
  | @add n T p ih =>
      change (∑ h : History (n + 1) × Bool,
        joint T (fun e => M e.castSucc) ρ h.1 *
          (M (Fin.last n)).entry (state h.1 p) h.2) = 1
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, row_sum, mul_one]
      exact ih (fun e => M e.castSucc) (fun e => hM e.castSucc)

theorem tv_nonneg {X : Type*} [Fintype X] (P Q : X → ℝ) : 0 ≤ totalVariation P Q := by
  exact div_nonneg (Finset.sum_nonneg (fun x _ => abs_nonneg _)) (by norm_num)

theorem tv_symm {X : Type*} [Fintype X] (P Q : X → ℝ) :
    totalVariation P Q = totalVariation Q P := by
  simp only [totalVariation, abs_sub_comm]

theorem row_error_le {A B : Kernel} {δ : ℝ}
    (h : |A.a - B.a| ≤ δ ∧ |A.b - B.b| ≤ δ) (i : Bool) :
    (∑ j, |A.entry i j - B.entry i j|) ≤ 2 * δ := by
  cases i <;> simp only [Fintype.sum_bool, Kernel.entry]
  · rw [show (1 - A.a) - (1 - B.a) = -(A.a - B.a) by ring, abs_neg]
    linarith [h.1]
  · rw [show (1 - A.b) - (1 - B.b) = -(A.b - B.b) by ring, abs_neg]
    linarith [h.2]

set_option maxHeartbeats 1000000 in
/-- Adding a child increases total variation by at most its worst conditional row error. -/
theorem extension_tv_le {X : Type*} [Fintype X] (P Q : X → ℝ) (g : X → Bool)
    (A B : Kernel) (δ : ℝ) (hA : A.Stochastic)
    (hQ : ∀ x, 0 ≤ Q x) (hQsum : ∑ x, Q x = 1)
    (hδ : |A.a - B.a| ≤ δ ∧ |A.b - B.b| ≤ δ) :
    totalVariation (fun h : X × Bool => P h.1 * A.entry (g h.1) h.2)
      (fun h : X × Bool => Q h.1 * B.entry (g h.1) h.2) ≤ totalVariation P Q + δ := by
  have pointwise : ∀ x, (∑ b, |P x * A.entry (g x) b - Q x * B.entry (g x) b|) ≤
      |P x - Q x| + Q x * (2 * δ) := by
    intro x
    calc
      (∑ b, |P x * A.entry (g x) b - Q x * B.entry (g x) b|) ≤
          ∑ b, (|P x - Q x| * A.entry (g x) b +
            Q x * |A.entry (g x) b - B.entry (g x) b|) := by
        apply Finset.sum_le_sum
        intro b hb
        calc
          |P x * A.entry (g x) b - Q x * B.entry (g x) b| =
              |(P x - Q x) * A.entry (g x) b +
                Q x * (A.entry (g x) b - B.entry (g x) b)| := by congr 1; ring
          _ ≤ |(P x - Q x) * A.entry (g x) b| +
              |Q x * (A.entry (g x) b - B.entry (g x) b)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (entry_nonneg hA _ _),
            abs_of_nonneg (hQ x)]
      _ = |P x - Q x| + Q x * (∑ b, |A.entry (g x) b - B.entry (g x) b|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, row_sum, mul_one]
      _ ≤ |P x - Q x| + Q x * (2 * δ) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (row_error_le hδ (g x)) (hQ x))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pointwise x)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hQsum, one_mul] at hsum
  unfold totalVariation
  rw [Fintype.sum_prod_type]
  linarith

theorem joint_tv_le {n : ℕ} (T : Tree n) (M N : Fin n → Kernel) (ρ : Bool → ℝ)
    (hM : ∀ e, (M e).Stochastic) (hN : ∀ e, (N e).Stochastic) (hρ : RootLaw ρ)
    (δ : Fin n → ℝ) (hδ : ∀ e, |(M e).a - (N e).a| ≤ δ e ∧
      |(M e).b - (N e).b| ≤ δ e) :
    totalVariation (joint T M ρ) (joint T N ρ) ≤ ∑ e, δ e := by
  induction T with
  | root => simp [joint, totalVariation]
  | @add n T p ih =>
      have hprev := ih (fun e => M e.castSucc) (fun e => N e.castSucc)
        (fun e => hM e.castSucc) (fun e => hN e.castSucc)
        (fun e => δ e.castSucc) (fun e => hδ e.castSucc)
      have hext := extension_tv_le
        (joint T (fun e => M e.castSucc) ρ) (joint T (fun e => N e.castSucc) ρ)
        (fun h => state h p) (M (Fin.last n)) (N (Fin.last n)) (δ (Fin.last n))
        (hM (Fin.last n))
        (joint_nonneg T _ ρ (fun e => hN e.castSucc) hρ)
        (joint_sum T _ ρ (fun e => hN e.castSucc) hρ) (hδ (Fin.last n))
      change totalVariation (joint (.add T p) M ρ) (joint (.add T p) N ρ) ≤
        totalVariation (joint T (fun e => M e.castSucc) ρ)
          (joint T (fun e => N e.castSucc) ρ) + δ (Fin.last n) at hext
      rw [Fin.sum_univ_castSucc]
      linarith

theorem marginal_tv_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (P Q : X → ℝ) :
    totalVariation (marginal f P) (marginal f Q) ≤ totalVariation P Q := by
  have hy : ∀ y, |marginal f P y - marginal f Q y| ≤
      ∑ x, if f x = y then |P x - Q x| else 0 := by
    intro y
    unfold marginal
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ x, ((if f x = y then P x else 0) - (if f x = y then Q x else 0))| ≤
          ∑ x, |(if f x = y then P x else 0) - (if f x = y then Q x else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by apply Finset.sum_congr rfl; intro x hx; split_ifs <;> simp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hy y)
  rw [Finset.sum_comm] at hsum
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  unfold totalVariation
  linarith

theorem approximable_distribution {n : ℕ} (T : Tree n) (M : Fin n → Kernel)
    (ρ : Bool → ℝ) (hM : ∀ e, (M e).Stochastic) (hρ : RootLaw ρ)
    (h : Approximable M) : DistributionApproximable T M ρ := by
  intro ε hε
  let δ : ℝ := ε / ((n : ℝ) + 1)
  have hδpos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨A, hA, m, hm, hclose⟩ := h δ hδpos
  refine ⟨A, hA, m, hm, ?_⟩
  rw [subdividedMarginal_eq_joint]
  have hb := joint_tv_le T (fun e => A.power (m e)) M ρ
    (fun e => power_stochastic hA _) hM hρ (fun _ => δ)
    (fun e => ⟨(hclose e).1.le, (hclose e).2.le⟩)
  have hsum : (∑ _e : Fin n, δ) = (n : ℝ) * δ := by simp
  rw [hsum] at hb
  apply hb.trans_lt
  dsimp [δ]
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (by nlinarith)

end SubdivisionClosure
