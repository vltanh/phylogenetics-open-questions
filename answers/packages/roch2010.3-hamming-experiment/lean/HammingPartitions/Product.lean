module

public import HammingPartitions.Minimax

/-! Under a product prior, the success of a joint rule is bounded by the
product of the optimal one-task successes. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

private lemma mixture_bound {Y D : Type} [Fintype Y] [Fintype D]
    (π : Y → ℝ) (hπ : law π) (d : D → ℝ) (hd : law d) (f : Y → D → ℝ)
    (b c : ℝ) (hl : ∀ y, b ≤ ∑ g, d g * f y g)
    (hu : ∀ g, (∑ y, π y * f y g) ≤ c) : b ≤ c := by
  calc
    b = ∑ y, π y * b := by rw [← Finset.sum_mul, hπ.2, one_mul]
    _ ≤ ∑ y, π y * ∑ g, d g * f y g :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hl y) (hπ.1 y)
    _ = ∑ g, d g * ∑ y, π y * f y g := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ =>
        Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ ≤ ∑ g, d g * c :=
      Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hu g) (hd.1 g)
    _ = c := by rw [← Finset.sum_mul, hd.2, one_mul]

private lemma parallel_bound {Θ X A : Type} [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (hG : ∀ θ x a, 0 ≤ G θ x a)
    (π : Θ → ℝ) (hπ : law π) (s : ℝ) (hs : 0 ≤ s)
    (hprior : ∀ g : X → A, (∑ θ, π θ * ∑ x, G θ x (g x)) < s)
    (M : ℕ) (g : (Fin M → X) → Fin M → A) :
    (∑ θ : Fin M → Θ, (∏ i, π (θ i)) * ∑ x, parallelGame M G θ x (g x)) ≤ s ^ M := by
  let F (x : X) (a : A) := ∑ θ, π θ * G θ x a
  have hF (x a) : 0 ≤ F x a :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (hπ.1 θ) (hG θ x a)
  have best (x : X) : ∃ a, ∀ a', F x a' ≤ F x a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (F x) Finset.univ_nonempty
    exact ⟨a, fun a' => ha a' (Finset.mem_univ _)⟩
  choose h hh using best
  have hbayes : (∑ x, F x (h x)) ≤ s := by
    unfold F
    rw [Finset.sum_comm]
    simpa only [Finset.mul_sum] using (hprior h).le
  calc
    _ = ∑ x, ∑ θ : Fin M → Θ, (∏ i, π (θ i)) * parallelGame M G θ x (g x) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ x, ∏ i, F (x i) (g x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [parallelGame, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun i (θ : Θ) => π θ * G θ (x i) (g x i))).symm
    _ ≤ ∑ x : Fin M → X, ∏ i, F (x i) (h (x i)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact Finset.prod_le_prod₀ (fun i _ => hF _ _) (fun i _ => hh _ _)
    _ = (∑ x, F x (h x)) ^ M := (Fintype.sum_pow (fun x => F x (h x)) M).symm
    _ ≤ s ^ M := pow_left_monotoneOn (n := M) (Finset.sum_nonneg fun x _ => hF _ _) hs hbayes

/-- Product of guessing games. Paper `lem:product`. -/
theorem amplify {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (hG : ∀ θ x a, 0 ≤ G θ x a)
    (M : ℕ) (s b : ℝ) (hs : 0 ≤ s) (hb : s ^ M < b)
    (hj : guarantee (parallelGame M G) b) : guarantee G s := by
  by_contra h
  obtain ⟨S, π, hπ, hprior⟩ := hard_prior G s h
  let P (θ : Fin M → S) := ∏ i, π (θ i)
  have hP : law P := by
    refine ⟨fun θ => Finset.prod_nonneg fun i _ => hπ.1 _, ?_⟩
    exact (Fintype.sum_pow π M).symm.trans (by rw [hπ.2, one_pow])
  let G' (θ : S) := G θ
  let : DecidableEq (Fin M → X) := fun _ _ => Classical.propDecidable _
  obtain ⟨d, hd, hdg⟩ := hj
  apply (not_le_of_gt hb)
  refine mixture_bound P hP d hd (fun θ g => ∑ x, parallelGame M G' θ x (g x)) b (s ^ M)
    (fun θ => hdg (fun i => θ i)) ?_
  exact parallel_bound G' (fun θ => hG θ) π hπ s hs hprior M

end HammingPartitions
