module

public import DisplayedAssignment.Risk

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

theorem recovery_bound {Ω H : Type} [Fintype Ω] (P : H → Ω → ℝ) (hn : ∀ e x, 0 ≤ P e x)
    (c : ℝ) (hc : 0 ≤ c) (h : H) (bad : Finset H) (n : ℕ)
    (miss : (Fin n → Ω) → Prop)
    (hm : ∀ x, miss x → ∃ e ∈ bad, kept (fun j => columns (P j) n) c e x) :
    chance (columns (P h) n) miss ≤ Real.sqrt c * ∑ e ∈ bad, affinity (P h) (P e) ^ n := by
  have hp (e : H) (x : Fin n → Ω) : 0 ≤ columns (P e) n x :=
    prod_nonneg fun _ _ => hn _ _
  have hu := fit_power (fun j => columns (P j) n) hp (columns (P h) n) (hp h) c 1
    hc one_pos h (by simp) bad miss hm
  simpa only [div_one, affinity_columns _ _ (hn _) (hn _)] using hu

theorem recovery_limit {Ω H : Type} [Fintype Ω] (P : H → Ω → ℝ)
    (hn : ∀ e x, 0 ≤ P e x) (ht : ∀ e, ∑ x, P e x = 1) (c : ℝ) (hc : 0 ≤ c)
    (h : H) (bad : Finset H) (hsep : ∀ e ∈ bad, P h ≠ P e)
    (miss : (n : ℕ) → (Fin n → Ω) → Prop)
    (hm : ∀ n x, miss n x → ∃ e ∈ bad, kept (fun j => columns (P j) n) c e x) :
    Tendsto (fun n => chance (columns (P h) n) (miss n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => ?_)
    (fun n => recovery_bound P hn c hc h bad n (miss n) (hm n)) ?_
  · refine sum_nonneg fun x _ => ?_
    split
    · exact prod_nonneg fun _ _ => hn _ _
    · exact le_rfl
  · have hz : Tendsto (fun n : ℕ => ∑ e ∈ bad, affinity (P h) (P e) ^ n) atTop (𝓝 0) := by
      have hlim := tendsto_finsetSum (f := fun e (n : ℕ) => affinity (P h) (P e) ^ n)
        (a := fun _ => 0) bad (fun e he => tendsto_pow_atTop_nhds_zero_of_lt_one
          (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (affinity_strict _ _ (hn h) (hn e) (ht h) (ht e) (hsep e he)))
      simpa using hlim
    simpa using hz.const_mul (Real.sqrt c)

end DisplayedAssignment
