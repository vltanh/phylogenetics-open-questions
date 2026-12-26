import CentroidSOCP.Grid

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

section Schedule
variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
variable {C : Axis K I J → Axis K I J → Prop}
variable {c d : K → ℝ} {a τ : I → ℝ} {b σ : J → ℝ}

theorem schedule_nonneg (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hτ : ∀ i, 0 ≤ τ i) (hσ : ∀ j, σ j < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ e, 0 ≤ schedule c d a τ b σ t e := by
  intro e
  rcases e with k | (i | j)
  · exact add_nonneg (mul_nonneg (by linarith) (hc k)) (mul_nonneg ht0 (hd k))
  · exact retire_nonneg (ha i) (hτ i)
  · exact appear_nonneg (hb j) (hσ j)

theorem common_support (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (k : K) (t : ℝ) (h : (1 - t) * c k + t * d k ≠ 0) : c k + d k ≠ 0 := by
  intro hz
  have hc0 : c k = 0 := by nlinarith [hc k, hd k]
  have hd0 : d k = 0 := by nlinarith [hc k, hd k]
  exact h (by simp [hc0, hd0])

/-- The candidate orthant and datum orthant supply all within-side
compatibilities; the conic ordering supplies every cross-side compatibility. -/
theorem schedule_sameOrthant
    (hsym : Symmetric C)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hτ : ∀ i, 0 ≤ τ i) (hσ : ∀ j, σ j < 1)
    (hleft : Admissible C (start (J := J) (c + d) (fun _ => 1)))
    (hright : Admissible C (finish (I := I) (c + d) (fun _ => 1)))
    (horder : ∀ i j, ¬ C (.inr (.inl i)) (.inr (.inr j)) → τ i ≤ σ j)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1)
    (hcut : ∀ i, t ≤ τ i ∨ τ i ≤ s) :
    SameOrthant C (schedule c d a τ b σ s) (schedule c d a τ b σ t) := by
  refine ⟨schedule_nonneg hc hd ha hb hτ hσ hs0 (hst.le.trans ht1),
    schedule_nonneg hc hd ha hb hτ hσ (hs0.trans hst.le) ht1, ?_⟩
  have hk (k : K) (h : schedule c d a τ b σ s (.inl k) ≠ 0 ∨
      schedule c d a τ b σ t (.inl k) ≠ 0) : (c + d) k ≠ 0 := by
    rcases h with h | h
    · exact common_support hc hd k s h
    · exact common_support hc hd k t h
  have hij (i : I) (j : J)
      (hi : retire (a i) (τ i) s ≠ 0 ∨ retire (a i) (τ i) t ≠ 0)
      (hj : appear (b j) (σ j) s ≠ 0 ∨ appear (b j) (σ j) t ≠ 0) :
      C (.inr (.inl i)) (.inr (.inr j)) := by
    by_contra hbad
    have hord := horder i j hbad
    rcases hcut i with ht | hs
    · have ht' : t ≤ σ j := ht.trans hord
      have hs' : s ≤ σ j := hst.le.trans ht'
      simp only [appear_of_le hs', appear_of_le ht', ne_eq, not_true_eq_false,
        or_self] at hj
    · have ht' : τ i ≤ t := hs.trans hst.le
      simp only [retire_of_le hs, retire_of_le ht', ne_eq, not_true_eq_false,
        or_self] at hi
  intro e f he hf
  rcases e with k | (i | j) <;> rcases f with k' | (i' | j')
  · exact hleft.2 _ _ (hk k he) (hk k' hf)
  · exact hleft.2 _ _ (hk k he) (by simp [start])
  · exact hright.2 _ _ (hk k he) (by simp [finish])
  · exact hleft.2 _ _ (by simp [start]) (hk k' hf)
  · exact hleft.2 _ _ (by simp [start]) (by simp [start])
  · exact hij i j' he hf
  · exact hright.2 _ _ (by simp [finish]) (hk k' hf)
  · exact hsym (hij i' j hf he)
  · exact hright.2 _ _ (by simp [finish]) (by simp [finish])

def potential (c d : K → ℝ) (a τ : I → ℝ) (b σ : J → ℝ) (t : ℝ) : ℝ :=
  (∑ k, (d k - c k) * ((1 - t) * c k + t * d k)) -
    (∑ i, (a i / τ i) * retire (a i) (τ i) t) +
    ∑ j, (b j / (1 - σ j)) * appear (b j) (σ j) t

theorem schedule_step_energy {s t : ℝ} (hst : s < t)
    (hτ : ∀ i, t ≤ τ i ∨ τ i ≤ s) (hσ : ∀ j, t ≤ σ j ∨ σ j ≤ s) :
    l2 (schedule c d a τ b σ s - schedule c d a τ b σ t) ^ 2 / (t - s) =
      potential c d a τ b σ t - potential c d a τ b σ s := by
  rw [l2_sq]
  simp only [Fintype.sum_sum_type, Pi.sub_apply, schedule, add_div, Finset.sum_div]
  simp_rw [common_step hst, retire_step hst (hτ _), appear_step hst (hσ _)]
  simp only [potential, mul_sub, Finset.sum_sub_distrib]
  ring

theorem schedule_endpoints
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hz : ∀ i, τ i = 0 → a i = 0)
    (hσ : ∀ j, 0 ≤ σ j ∧ σ j < 1) :
    schedule c d a τ b σ 0 = start c a ∧ schedule c d a τ b σ 1 = finish d b := by
  constructor <;> funext e <;> rcases e with k | (i | j)
  · simp [schedule, start]
  · exact (retire_endpoints (hτ i).1 (hτ i).2 (hz i)).1
  · exact (appear_endpoints (hσ j).1 (hσ j).2).1
  · simp [schedule, finish]
  · exact (retire_endpoints (hτ i).1 (hτ i).2 (hz i)).2
  · exact (appear_endpoints (hσ j).1 (hσ j).2).2

theorem potential_endpoints
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hz : ∀ i, τ i = 0 → a i = 0)
    (hσ : ∀ j, 0 ≤ σ j ∧ σ j < 1) :
    potential c d a τ b σ 1 - potential c d a τ b σ 0 =
      (∑ k, (c k - d k) ^ 2) + (∑ i, a i ^ 2 / τ i) +
        ∑ j, b j ^ 2 / (1 - σ j) := by
  have hL0 (i : I) := (retire_endpoints (hτ i).1 (hτ i).2 (hz i)).1
  have hL1 (i : I) := (retire_endpoints (hτ i).1 (hτ i).2 (hz i)).2
  have hR0 (j : J) := (appear_endpoints (b := b j) (hσ j).1 (hσ j).2).1
  have hR1 (j : J) := (appear_endpoints (b := b j) (hσ j).1 (hσ j).2).2
  simp only [potential, hL0, hL1, hR0, hR1, sub_self, zero_mul, one_mul,
    zero_add, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]
  have hk : (∑ k, (d k - c k) * d k) - (∑ k, (d k - c k) * c k) =
      ∑ k, (c k - d k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hi : (∑ i, a i / τ i * a i) = ∑ i, a i ^ 2 / τ i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hj : (∑ j, b j / (1 - σ j) * b j) = ∑ j, b j ^ 2 / (1 - σ j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hi, hj]
  linarith

/-- An arbitrary conic feasible point gives a genuine finite orthant path and
therefore an upper distance certificate. No optimal-support assumption occurs. -/
theorem cone_upper_bound {v : I → ℝ} {w : J → ℝ}
    (hsym : Symmetric C)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (hleft : Admissible C (start (J := J) (c + d) (fun _ => 1)))
    (hright : Admissible C (finish (I := I) (c + d) (fun _ => 1)))
    (hx : Admissible C (start (J := J) c a))
    (hy : Admissible C (finish (I := I) d b))
    (hcone : ConeFeasible C a b v w) :
    intrinsicDistance C (start c a) (finish d b) ^ 2 ≤ coneValue c d a b v w := by
  let τ : I → ℝ := fun i => leftTime (a i) (v i)
  let σ : J → ℝ := fun j => rightTime (b j) (w j)
  have hτ (i : I) : 0 ≤ τ i ∧ τ i ≤ 1 :=
    ⟨left_time_nonneg _ (hcone.v_nonneg i), left_time_le_one _ (hcone.v_nonneg i)⟩
  have hσ (j : J) : 0 ≤ σ j ∧ σ j < 1 := right_time_bounds (hb j) (hcone.w_nonneg j)
  have hz (i : I) : τ i = 0 → a i = 0 := left_time_zero (hcone.v_nonneg i)
  obtain ⟨g⟩ := grid_exists τ σ hτ (fun j => ⟨(hσ j).1, (hσ j).2.le⟩)
  let p : Fin (g.n + 1) → Axis K I J → ℝ := fun r => schedule c d a τ b σ (g.time r)
  have ht (r : Fin g.n) : g.time r.castSucc < g.time r.succ :=
    g.increasing (by exact r.castSucc_lt_succ)
  have hp (r : Fin g.n) : SameOrthant C (p r.castSucc) (p r.succ) := by
    apply schedule_sameOrthant hsym hc hd ha (fun j => (hb j).le)
      (fun i => (hτ i).1) (fun j => (hσ j).2) hleft hright
    · intro i j hij
      exact cone_time_order (hb j) (hcone.v_nonneg i) (hcone.w_nonneg j)
        (hcone.product i j hij)
    · exact (grid_bounds g _).1
    · exact ht r
    · exact (grid_bounds g _).2
    · exact g.left_cut r
  let path := timedOfVertices g.n p g.time ht hp
  have hunit : path.duration = 1 := by
    rw [timedOfVertices_duration, g.first, g.last]
    ring
  have hends := schedule_endpoints (c := c) (d := d) (b := b) hτ hz hσ
  have hp0 : p 0 = start c a := by dsimp [p]; rw [g.first, hends.1]
  have hp1 : p (Fin.last g.n) = finish d b := by dsimp [p]; rw [g.last, hends.2]
  have hupper : intrinsicDistance C (start c a) (finish d b) ^ 2 ≤ path.energy := by
    have h := timed_upper_bound (hp0.symm ▸ hx) (hp1.symm ▸ hy) path hunit
    simpa only [hp0, hp1] using h
  have henergy : path.energy = (∑ k, (c k - d k) ^ 2) +
      (∑ i, a i ^ 2 / τ i) + ∑ j, b j ^ 2 / (1 - σ j) := by
    rw [timedOfVertices_energy]
    have hstep (r : Fin g.n) :
        l2 (p r.castSucc - p r.succ) ^ 2 / (g.time r.succ - g.time r.castSucc) =
          potential c d a τ b σ (g.time r.succ) -
            potential c d a τ b σ (g.time r.castSucc) :=
      schedule_step_energy (ht r) (g.left_cut r) (g.right_cut r)
    simp_rw [hstep]
    rw [fin_telescope g.n (fun r => potential c d a τ b σ (g.time r))]
    simpa only [g.first, g.last] using (potential_endpoints (c := c) (d := d) (b := b) hτ hz hσ)
  have hleftsum : (∑ i, a i ^ 2 / τ i) ≤ ∑ i, (a i ^ 2 + v i) :=
    Finset.sum_le_sum (fun i _ => left_time_energy (hcone.v_nonneg i))
  have hrightsum : (∑ j, b j ^ 2 / (1 - σ j)) = ∑ j, (b j ^ 2 + w j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact right_time_energy (hb j) (hcone.w_nonneg j)
  rw [henergy, hrightsum] at hupper
  unfold coneValue baseline
  simp only [Finset.sum_add_distrib] at hleftsum hupper
  linarith

end Schedule
end CentroidSOCP
