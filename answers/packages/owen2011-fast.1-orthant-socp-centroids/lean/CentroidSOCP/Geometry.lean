import CentroidSOCP.Defs

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

theorem l2_nonneg {E : Type*} [Fintype E] (x : E → ℝ) : 0 ≤ l2 x := norm_nonneg _

@[simp] theorem l2_zero {E : Type*} [Fintype E] : l2 (0 : E → ℝ) = 0 := by
  simp [l2]

theorem l2_sq {E : Type*} [Fintype E] (x : E → ℝ) : l2 x ^ 2 = ∑ e, x e ^ 2 := by
  exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

section Paths
variable {E : Type*} [Fintype E] {C : E → E → Prop}

theorem zero_segment {x : E → ℝ} (hx : Admissible C x) : SameOrthant C x 0 := by
  refine ⟨hx.1, fun _ => le_rfl, ?_⟩
  intro e f he hf
  exact hx.2 e f (by simpa using he) (by simpa using hf)

theorem segment_zero {y : E → ℝ} (hy : Admissible C y) : SameOrthant C 0 y := by
  refine ⟨fun _ => le_rfl, hy.1, ?_⟩
  intro e f he hf
  exact hy.2 e f (by simpa using he) (by simpa using hf)

def coneChain {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y) : Chain C x y :=
  .cons (zero_segment hx) (.cons (segment_zero hy) (.nil y))

theorem chain_length_nonneg {x y : E → ℝ} (p : Chain C x y) : 0 ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (l2_nonneg _) ih

theorem intrinsic_nonneg {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y) :
    0 ≤ intrinsicDistance C x y := by
  apply le_csInf (s := {r : ℝ | ∃ p : Chain C x y, p.length = r})
    ⟨(coneChain hx hy).length, coneChain hx hy, rfl⟩
  rintro r ⟨p, rfl⟩
  exact chain_length_nonneg p

theorem intrinsic_le_chain {x y : E → ℝ} (p : Chain C x y) :
    intrinsicDistance C x y ≤ p.length := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact chain_length_nonneg p
  · exact ⟨p, rfl⟩

end Paths

/-- The two-term Cauchy inequality in a form suited to timed segments. -/
theorem two_term_energy {x y a b c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h₁ : x ^ 2 ≤ a * b) (h₂ : y ^ 2 ≤ c * d) :
    (x + y) ^ 2 ≤ (a + c) * (b + d) := by
  have hp : x ^ 2 * y ^ 2 ≤ (a * b) * (c * d) :=
    mul_le_mul h₁ h₂ (sq_nonneg y) (mul_nonneg ha hb)
  have hcross : 2 * x * y ≤ a * d + c * b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg (a * d - c * b)]
  nlinarith

section Timed
variable {E : Type*} [Fintype E] {C : E → E → Prop}

theorem timed_duration_nonneg {x y : E → ℝ} (p : TimedChain C x y) : 0 ≤ p.duration := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ hdt _ ih => exact add_nonneg hdt.le ih

theorem timed_energy_nonneg {x y : E → ℝ} (p : TimedChain C x y) : 0 ≤ p.energy := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ hdt _ ih => exact add_nonneg (div_nonneg (sq_nonneg _) hdt.le) ih

theorem timed_length_sq_le {x y : E → ℝ} (p : TimedChain C x y) :
    p.path.length ^ 2 ≤ p.duration * p.energy := by
  induction p with
  | nil => simp [TimedChain.path, Chain.length, TimedChain.duration, TimedChain.energy]
  | @cons x y z h dt hdt p ih =>
      change (l2 (x - y) + p.path.length) ^ 2 ≤
        (dt + p.duration) * (l2 (x - y) ^ 2 / dt + p.energy)
      apply two_term_energy (l2_nonneg _) (chain_length_nonneg _)
        hdt.le (div_nonneg (sq_nonneg _) hdt.le)
        (timed_duration_nonneg p) (timed_energy_nonneg p) _ ih
      exact le_of_eq (by field_simp [ne_of_gt hdt])

/-- Every unit-time compatible polygonal path is an upper certificate. -/
theorem timed_upper_bound {x y : E → ℝ} (hx : Admissible C x) (hy : Admissible C y)
    (p : TimedChain C x y) (hunit : p.duration = 1) :
    intrinsicDistance C x y ^ 2 ≤ p.energy := by
  have hpath := (sq_le_sq₀ (intrinsic_nonneg hx hy) (chain_length_nonneg p.path)).2
    (intrinsic_le_chain p.path)
  have henergy := timed_length_sq_le p
  rw [hunit, one_mul] at henergy
  exact hpath.trans henergy

def timedOfVertices : (n : ℕ) → (p : Fin (n + 1) → E → ℝ) →
    (t : Fin (n + 1) → ℝ) →
    (∀ i : Fin n, t i.castSucc < t i.succ) →
    (∀ i : Fin n, SameOrthant C (p i.castSucc) (p i.succ)) →
    TimedChain C (p 0) (p (Fin.last n))
  | 0, p, _, _, _ => .nil (p 0)
  | n + 1, p, t, ht, hp =>
      .cons (hp 0) (t (Fin.succ 0) - t 0) (sub_pos.mpr (ht 0))
        (timedOfVertices n (fun i => p i.succ) (fun i => t i.succ)
          (fun i => ht i.succ) (fun i => hp i.succ))

theorem timedOfVertices_duration (n : ℕ) (p : Fin (n + 1) → E → ℝ)
    (t : Fin (n + 1) → ℝ) (ht : ∀ i : Fin n, t i.castSucc < t i.succ)
    (hp : ∀ i : Fin n, SameOrthant C (p i.castSucc) (p i.succ)) :
    (timedOfVertices n p t ht hp).duration = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp [timedOfVertices, TimedChain.duration]
  | succ n ih =>
      simp only [timedOfVertices, TimedChain.duration]
      rw [ih]
      simp only [Fin.succ_last]
      ring

theorem timedOfVertices_energy (n : ℕ) (p : Fin (n + 1) → E → ℝ)
    (t : Fin (n + 1) → ℝ) (ht : ∀ i : Fin n, t i.castSucc < t i.succ)
    (hp : ∀ i : Fin n, SameOrthant C (p i.castSucc) (p i.succ)) :
    (timedOfVertices n p t ht hp).energy =
      ∑ i : Fin n, l2 (p i.castSucc - p i.succ) ^ 2 / (t i.succ - t i.castSucc) := by
  induction n with
  | zero => simp [timedOfVertices, TimedChain.energy]
  | succ n ih =>
      simp only [timedOfVertices, TimedChain.energy, Fin.sum_univ_succ]
      rw [ih]
      simp only [Fin.castSucc_zero, Fin.castSucc_succ]

end Timed

theorem fin_telescope (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ]
      rw [ih (fun i => f i.succ)]
      simp only [Fin.succ_last]
      ring

end CentroidSOCP
