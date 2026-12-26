module

public import ShortLocusSummary.Concentration

@[expose] public section

open scoped BigOperators

namespace ShortLocusSummary

private theorem push_law {α : Type*} [Fintype α]
    (p : α → ℝ) (hp : isLaw p) (kernel : α → Quartet → ℝ)
    (hk : ∀ a, isLaw (kernel a)) : isLaw (pushLaw p kernel) := by
  refine ⟨fun q => Finset.sum_nonneg (fun a _ => mul_nonneg (hp.1 a) ((hk a).1 q)), ?_⟩
  unfold pushLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun a => (hk a).2, mul_one]
  exact hp.2

/-- A categorical kernel changes a target-versus-rival gap by at most
twice the total variation between its source laws. -/
theorem push_margin_perturbation {α : Type*} [Fintype α]
    (p r : α → ℝ) (kernel : α → Quartet → ℝ)
    (hk : ∀ a q, 0 ≤ kernel a q ∧ kernel a q ≤ 1)
    (target rival : Quartet) :
    pushLaw r kernel target - pushLaw r kernel rival - 2 * totalVariation p r ≤
      pushLaw p kernel target - pushLaw p kernel rival := by
  have hbound :
      (∑ a, (r a - p a) * (kernel a target - kernel a rival)) ≤ ∑ a, |p a - r a| := by
    apply Finset.sum_le_sum
    intro a _
    obtain ⟨hta, htb⟩ := hk a target
    obtain ⟨hra, hrb⟩ := hk a rival
    have hb : |kernel a target - kernel a rival| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      _ ≤ |(r a - p a) * (kernel a target - kernel a rival)| := le_abs_self _
      _ = |p a - r a| * |kernel a target - kernel a rival| := by
        rw [abs_mul, abs_sub_comm (r a) (p a)]
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hb
  have heq :
      (∑ a, (r a - p a) * (kernel a target - kernel a rival)) =
        pushLaw r kernel target - pushLaw r kernel rival -
          (pushLaw p kernel target - pushLaw p kernel rival) := by
    unfold pushLaw
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq] at hbound
  unfold totalVariation
  linarith

/-- A uniform fixed-tree gap and a uniform approximation bound imply the
independent-schedule failure bound. Observation types may vary by locus. -/
theorem schedule_error_of_variation {m : ℕ} {α : Fin m → Type*}
    [∀ j, Fintype (α j)] (p r : (j : Fin m) → α j → ℝ)
    (hp : ∀ j, isLaw (p j))
    (kernel : (j : Fin m) → α j → Quartet → ℝ)
    (hk : ∀ j a, isLaw (kernel j a))
    (target : Quartet) (g ε : ℝ) (hgap : 2 * ε < g)
    (hfixed : ∀ j q, q ≠ target → g ≤
      pushLaw (r j) (kernel j) target - pushLaw (r j) (kernel j) q)
    (hclose : ∀ j, totalVariation (p j) (r j) ≤ ε) :
    sampleError (fun j => pushLaw (p j) (kernel j)) target ≤
      2 * Real.exp (-(m : ℝ) * (g - 2 * ε)^2 / 2) := by
  apply sample_margin _ (fun j => push_law (p j) (hp j) (kernel j) (hk j)) target _
    (sub_pos.mpr hgap)
  intro j q hq
  have hb (a : α j) (u : Quartet) : 0 ≤ kernel j a u ∧ kernel j a u ≤ 1 := by
    refine ⟨(hk j a).1 u, ?_⟩
    rw [← (hk j a).2]
    exact Finset.single_le_sum (fun v _ => (hk j a).1 v) (Finset.mem_univ u)
  linarith [push_margin_perturbation (p j) (r j) (kernel j) hb target q,
    hfixed j q hq, hclose j]

/-- Uniform tie breaking among profiled quartets is a stochastic kernel. -/
theorem infer_law_normalized {L : ℕ} (x : Locus L) : isLaw (inferLaw x) := by
  classical
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun r => mlProfile r x)
    (Finset.univ_nonempty (α := Quartet))
  have hm : q ∈ mlTies x := by
    show q ∈ Finset.univ.filter _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hq r (Finset.mem_univ _)⟩
  have hc : ((mlTies x).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨q, hm⟩)
  refine ⟨fun r => ?_, ?_⟩
  · unfold inferLaw
    split
    · positivity
    · exact le_rfl
  · unfold inferLaw
    rw [← Finset.sum_filter]
    simp [hc]

/-- The finite-sample transfer for exact CFN likelihood with uniform
ties, allowing each locus to have a different length. -/
theorem cfn_schedule_error {m : ℕ} (lengths : Fin m → ℕ)
    (p r : (j : Fin m) → Locus (lengths j) → ℝ) (hp : ∀ j, isLaw (p j))
    (target : Quartet) (g ε : ℝ) (hgap : 2 * ε < g)
    (hfixed : ∀ j q, q ≠ target → g ≤
      pushLaw (r j) inferLaw target - pushLaw (r j) inferLaw q)
    (hclose : ∀ j, totalVariation (p j) (r j) ≤ ε) :
    sampleError (fun j => pushLaw (p j) inferLaw) target ≤
      2 * Real.exp (-(m : ℝ) * (g - 2 * ε)^2 / 2) :=
  schedule_error_of_variation p r hp (fun _ => inferLaw)
    (fun _ => infer_law_normalized) target g ε hgap hfixed hclose

end ShortLocusSummary
