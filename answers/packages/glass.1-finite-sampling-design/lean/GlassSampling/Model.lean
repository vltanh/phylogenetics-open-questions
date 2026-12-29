import GlassSampling.Algebra

namespace GlassSampling
open Polynomial

theorem kingman_cast (n : ℕ) :
    (kingmanExponent n : ℝ) = ((n : ℝ) + 3) * (n + 2) / 2 := by
  induction n with
  | zero => norm_num [kingmanExponent]
  | succ n ih => simp only [kingmanExponent, Nat.cast_add, Nat.cast_ofNat, ih]; ring

theorem kingman_strictMono : StrictMono kingmanExponent := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [kingmanExponent]
  omega

theorem count_rate (s : Counts) : (countExponent s : ℝ) = totalRate s := by
  rw [countExponent, kingman_cast]
  simp only [totalRate, Nat.cast_add]

theorem rate_partition (s : Counts) :
    totalRate s = goodRate s + badRate s + withinA s + withinB s + withinC s := by
  simp only [totalRate, goodRate, badRate, withinA, withinB, withinC]
  ring

theorem children_lower (s : Counts) (e : ℝ × Counts) (he : e ∈ children s) :
    countExponent e.2 < countExponent s := by
  apply kingman_strictMono
  have hm {n : ℕ} {w : ℝ} {t : Counts}
      (h : e ∈ (if n = 0 then [] else [(w, t)])) : n ≠ 0 ∧ e = (w, t) := by
    by_cases hn : n = 0
    · simp [hn] at h
    · simpa [hn] using And.intro hn h
  simp only [children, List.mem_append] at he
  rcases he with (ha | hb) | hc
  · obtain ⟨h, rfl⟩ := hm ha
    simp only [downA, Prod.fst, Prod.snd]
    omega
  · obtain ⟨h, rfl⟩ := hm hb
    simp only [downB, Prod.fst, Prod.snd]
    omega
  · obtain ⟨h, rfl⟩ := hm hc
    simp only [downC, Prod.fst, Prod.snd]
    omega

theorem count_positive (s : Counts) : 0 < countExponent s := by
  have h : kingmanExponent 0 ≤ kingmanExponent (s.1.1 + s.1.2 + s.2) :=
    kingman_strictMono.monotone (Nat.zero_le _)
  simpa [countExponent, kingmanExponent] using lt_of_lt_of_le (by decide : 0 < 3) h

theorem kingman_system_exists : ∃ D : Triangular Counts,
    D.exponent = countExponent ∧ D.edges = children := by
  exact ⟨⟨countExponent, children, children_lower, count_positive⟩, rfl, rfl⟩

theorem children_sum (s : Counts) (f : Counts → ℝ) :
    ((children s).attach.map (fun e => e.val.1 * f e.val.2)).sum =
      withinA s * f (downA s) + withinB s * f (downB s) + withinC s * f (downC s) := by
  rw [List.attach_map_val (f := fun e : ℝ × Counts => e.1 * f e.2)]
  rcases s with ⟨⟨a, b⟩, c⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [children, ha, hb, hc, withinA, withinB, withinC] <;> ring

theorem children_balance (s : Counts) :
    (countExponent s : ℝ) = goodRate s + badRate s +
      ((children s).attach.map (fun e => e.val.1)).sum := by
  have hs := children_sum s (fun _ => 1)
  simp only [mul_one] at hs
  rw [count_rate, hs, rate_partition]
  ring

/-- Conservation follows from the constructed backward equations, by uniqueness. -/
theorem spectral_conservation {α : Type*} (D : Triangular α) (g b : α → ℝ)
    (hbalance : ∀ s, (D.exponent s : ℝ) = g s + b s +
      ((D.edges s).attach.map (fun e => e.val.1)).sum) :
    ∀ s, euler (build D (fun _ => 1) s) = build D g s + build D b s := by
  let S := build D (fun _ : α => 1)
  let G := build D g
  let B := build D b
  have hS : Backward D (fun _ => 1) S := build_backward D _
  have hG : Backward D g G := build_backward D g
  have hB : Backward D b B := build_backward D b
  have hF : Backward D (fun s => g s + b s) (fun s => euler (S s)) := by
    intro s
    constructor
    · change (euler (S s)).eval 1 = g s + b s
      rw [(hS s).2]
      simp only [eval_sub, eval_mul, eval_C, (hS s).1, mul_one, eval_listSum,
        List.map_map, Function.comp_def]
      simp only [(hS _).1, mul_one]
      linarith [hbalance s]
    · have h := congrArg euler (hS s).2
      simpa only [euler_sub, euler_C_mul, euler_list_sum, List.map_map,
        Function.comp_def] using h
  have hGB : Backward D (fun s => g s + b s) (fun s => G s + B s) := by
    intro s
    constructor
    · simp only [eval_add, (hG s).1, (hB s).1]
    · rw [euler_add, (hG s).2, (hB s).2]
      simp only [mul_add, List.sum_map_add]
      ring
  have hu := backward_unique D (fun s => g s + b s) _ _ hF hGB
  intro s
  exact congrFun hu s

/-- Concrete all-count Kingman instantiation of the constructive spectral theorem. -/
theorem kingman_spectral_family :
    ∃ D : Triangular Counts, D.exponent = countExponent ∧ D.edges = children ∧
      Backward D (fun _ => 1) (build D (fun _ => 1)) ∧
      Backward D goodRate (build D goodRate) ∧
      Backward D badRate (build D badRate) ∧
      (∀ s, euler (build D (fun _ => 1) s) = build D goodRate s + build D badRate s) := by
  obtain ⟨D, hq, he⟩ := kingman_system_exists
  refine ⟨D, hq, he, build_backward D _, build_backward D _, build_backward D _, ?_⟩
  apply spectral_conservation
  intro s
  rw [List.attach_map_val (f := fun e : ℝ × Counts => e.1), hq, he]
  simpa only [List.attach_map_val (f := fun e : ℝ × Counts => e.1)] using children_balance s

theorem weighted_conserves {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly) (h : ∀ s ∈ U, euler (S s) = G s + E s) :
    Conserves (weightedMark U ρ S G E) := by
  classical
  simp only [Conserves, weightedMark, euler_finset_sum, euler_C_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [h s hs, mul_add]

theorem weighted_vanishes {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly)
    (h : ∀ s ∈ U, (S s).coeff 0 = 0 ∧ (G s).coeff 0 = 0 ∧ (E s).coeff 0 = 0) :
    Vanishes (weightedMark U ρ S G E) := by
  classical
  simp only [Vanishes, weightedMark, finsetSum_coeff, coeff_C_mul]
  refine ⟨Finset.sum_eq_zero ?_, Finset.sum_eq_zero ?_, Finset.sum_eq_zero ?_⟩
  · intro s hs; simp [(h s hs).1]
  · intro s hs; simp [(h s hs).2.1]
  · intro s hs; simp [(h s hs).2.2]

end GlassSampling
