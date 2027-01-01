module

public import CriticalCensus.Extinction
public import CriticalCensus.Transfer

@[expose] public noncomputable section

namespace CriticalCensus

theorem census_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ ¬ Expanding b M R := by
  rw [census_reduction hM hne hR hF, extinction_criterion hb hM hR]

theorem critical_erasure {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) * ((1 / Real.sqrt b)^2) = 1 ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hsq : 1 < Real.sqrt b := (Real.lt_sqrt zero_le_one).mpr (by simpa using hb')
  have hsq' : 0 < Real.sqrt b := by linarith
  let p : ℝ := 1 / Real.sqrt b
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hsq').mpr hsq
  have east : (b : ℝ) * p ^ 2 = 1 := by
    unfold p
    rw [div_pow, Real.sq_sqrt (by positivity), one_pow, mul_one_div, div_self (by linarith)]
  have hm : Stochastic (erasure p) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [erasure] <;> linarith
    · intro i
      fin_cases i <;> simp [erasure, Fin.sum_univ_two]
  refine ⟨east, hm, ?_⟩
  have hR : Closed (erasure p) ({1} : Set (Fin 2)) := by
    intro i hi j hj
    simp only [Set.mem_singleton_iff] at hi hj
    subst i
    fin_cases j <;> simp_all only [Fin.zero_eta, Fin.mk_one, not_true_eq_false]
    simp [erasure]
  have hF : Forgets b (erasure p) {1} := by
    intro ε hε
    refine ⟨0, fun n _ i hi j hj => ?_⟩
    apply distance_le
    intro f _
    rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj, sub_self, abs_zero]
    exact hε.le
  rw [census_criterion hb hm (Set.singleton_nonempty _) hR hF, not_not]
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ⟨0, by norm_num⟩, ?_, ?_⟩
  · intro i; change 0 ≤ (if i = 0 then (1 : ℝ) else 0); split <;> norm_num
  · intro i hi
    rw [Set.mem_singleton_iff.mp hi]
    norm_num
  · intro i hi
    have e : i = 0 := by by_contra h; simp [h] at hi
    subst i
    simp [erasure]
    nlinarith [mul_pos (show 0 < (b:ℝ) by linarith) (mul_pos hp (sub_pos.mpr hp'))]

end CriticalCensus
