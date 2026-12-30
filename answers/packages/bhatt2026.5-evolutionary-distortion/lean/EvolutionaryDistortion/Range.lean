import EvolutionaryDistortion.Defs

noncomputable section
namespace EvolutionaryDistortion

variable {I : Type*} [Fintype I] [Nonempty I]

theorem le_finiteMax (x : I → ℝ) (i : I) : x i ≤ finiteMax x :=
  Finset.le_sup' x (Finset.mem_univ i)

theorem finiteMax_le (x : I → ℝ) (r : ℝ) (h : ∀ i, x i ≤ r) : finiteMax x ≤ r :=
  Finset.sup'_le Finset.univ_nonempty x (fun i _ => h i)

theorem finiteMax_attained (x : I → ℝ) : ∃ i, finiteMax x = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi⟩

theorem spread_attained (x : I → ℝ) : ∃ i j, spread x = x i - x j := by
  obtain ⟨i, hi⟩ := finiteMax_attained x
  obtain ⟨j, hj⟩ := finiteMax_attained (fun i => -x i)
  exact ⟨i, j, by simp [spread, hi, hj, sub_eq_add_neg]⟩

theorem sub_le_spread (x : I → ℝ) (i j : I) : x i - x j ≤ spread x := by
  have h₁ := le_finiteMax x i
  have h₂ := le_finiteMax (fun i => -x i) j
  dsimp [spread]
  linarith

theorem spread_le (x : I → ℝ) (r : ℝ) (h : ∀ i j, x i - x j ≤ r) : spread x ≤ r := by
  obtain ⟨i, j, hij⟩ := spread_attained x
  rw [hij]
  exact h i j

theorem spread_nonneg (x : I → ℝ) : 0 ≤ spread x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using sub_le_spread x i i

theorem spread_zero_iff (x : I → ℝ) : spread x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro h i j
    have h₁ := sub_le_spread x i j
    have h₂ := sub_le_spread x j i
    linarith
  · intro h
    apply le_antisymm
    · apply spread_le
      intro i j
      rw [h i j, sub_self]
    · exact spread_nonneg x

theorem spread_neg (x : I → ℝ) : spread (fun i => -x i) = spread x := by
  apply le_antisymm <;> apply spread_le
  · intro i j
    have h := sub_le_spread x j i
    linarith
  · intro i j
    have h := sub_le_spread (fun i => -x i) j i
    linarith

theorem spread_scale (x : I → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    spread (fun i => c*x i) = c * spread x := by
  apply le_antisymm
  · apply spread_le
    intro i j
    have h := mul_le_mul_of_nonneg_left (sub_le_spread x i j) hc
    linarith
  · obtain ⟨i, j, h⟩ := spread_attained x
    have h' := sub_le_spread (fun i => c*x i) i j
    rw [h]
    linarith

theorem tropical_nonneg (u v : I → ℝ) : 0 ≤ tropical u v := spread_nonneg _

theorem tropical_symm (u v : I → ℝ) : tropical u v = tropical v u := by
  have h := spread_neg (fun i => v i-u i)
  simpa [tropical] using h

theorem tropical_shifts (u v : I → ℝ) (c d : ℝ) :
    tropical (fun i => u i+c) (fun i => v i+d) = tropical u v := by
  apply le_antisymm <;> apply spread_le
  · intro i j
    have h := sub_le_spread (fun k => u k-v k) i j
    change _ ≤ tropical u v at h
    linarith
  · intro i j
    have h := sub_le_spread (fun k => (u k+c)-(v k+d)) i j
    change _ ≤ tropical (fun i => u i+c) (fun i => v i+d) at h
    linarith

theorem tropical_scale (u v : I → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    tropical (fun i => c*u i) (fun i => c*v i) = c*tropical u v := by
  have h : (fun i => c*u i-c*v i) = (fun i => c*(u i-v i)) := by
    funext i; ring
  simpa only [tropical, h] using spread_scale (fun i => u i-v i) c hc

theorem hilbert_logKernel (f : ℝ → ℝ) (u v : I → ℝ) :
    hilbert (f ∘ u) (f ∘ v) = tropical (logKernel f ∘ u) (logKernel f ∘ v) := by
  have h := spread_neg (fun i => Real.log (f (u i))-Real.log (f (v i)))
  change spread (fun i => Real.log (f (u i)) - Real.log (f (v i))) =
    spread (fun i => -Real.log (f (u i)) - -Real.log (f (v i)))
  convert h.symm using 2
  funext i
  ring

/-- The classical exponential identity, included to fix the biological units. -/
theorem exponential_identity (u v : I → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    hilbert (fun i => Real.exp (-c*u i)) (fun i => Real.exp (-c*v i)) = c*tropical u v := by
  rw [show (fun i => Real.exp (-c*u i)) = (fun t => Real.exp (-c*t)) ∘ u from rfl,
    show (fun i => Real.exp (-c*v i)) = (fun t => Real.exp (-c*t)) ∘ v from rfl,
    hilbert_logKernel]
  simpa [logKernel, Function.comp_def] using tropical_scale u v c hc

theorem common_diameter_straddles (u v : I → ℝ) (h : finiteMax u = finiteMax v) :
    Straddles u v := by
  obtain ⟨i, hi⟩ := finiteMax_attained v
  obtain ⟨j, hj⟩ := finiteMax_attained u
  constructor
  · exact ⟨i, by have := le_finiteMax u i; linarith⟩
  · exact ⟨j, by have := le_finiteMax v j; linarith⟩

theorem cherry_ultra {s H : ℝ} (hs : 0 ≤ s) (hH : s ≤ H) : Ultra3 (cherry s H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; by_cases hi : i=0 <;> simp [cherry, hi] <;> linarith
  · simpa [cherry] using hH
  · simp [cherry]
  · simp [cherry]

theorem cherry_interval {L s H : ℝ} (hLs : L ≤ s) (hsH : s ≤ H) :
    InInterval L H (cherry s H) := by
  intro i
  by_cases hi : i=0
  · simpa [cherry, hi] using And.intro hLs hsH
  · simp [cherry, hi, hLs.trans hsH]

theorem cherry_max {s H : ℝ} (hsH : s ≤ H) : finiteMax (cherry s H) = H := by
  apply le_antisymm
  · apply finiteMax_le
    intro i; by_cases hi : i=0 <;> simp [cherry, hi, hsH]
  · simpa [cherry] using le_finiteMax (cherry s H) (1 : Fin 3)

theorem tropical_cherries (s t H : ℝ) : tropical (cherry s H) (cherry t H) = |s-t| := by
  apply le_antisymm
  · apply spread_le
    intro i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [cherry, hi, hj]
    · linarith [le_abs_self (s - t)]
    · linarith [neg_le_abs (s - t)]
  · apply abs_le.mpr
    constructor
    · have h := sub_le_spread (fun i => cherry s H i-cherry t H i) 1 0
      change _ ≤ tropical (cherry s H) (cherry t H) at h
      norm_num [cherry] at h
      linarith
    · have h := sub_le_spread (fun i => cherry s H i-cherry t H i) 0 1
      simpa [tropical, cherry] using h

theorem map_cherry (g : ℝ → ℝ) (s H : ℝ) : g ∘ cherry s H = cherry (g s) (g H) := by
  funext i
  by_cases hi : i=0 <;> simp [cherry, hi, Function.comp_def]

theorem tropical_cherries_full (s t H K : ℝ) :
    tropical (cherry s H) (cherry t K) = |(s-t)-(H-K)| := by
  have heq : (fun i => cherry s H i-cherry t K i) =
      (fun i => cherry (s-t) (H-K) i-cherry 0 0 i) := by
    funext i
    by_cases hi : i=0 <;> simp [cherry, hi]
  have hshift := tropical_shifts (cherry (s-t) (H-K)) (cherry 0 0) 0 (H-K)
  have hconst : (fun i => cherry 0 0 i+(H-K)) = cherry (H-K) (H-K) := by
    funext i
    by_cases hi : i=0 <;> simp [cherry, hi]
  change spread _ = _
  rw [heq]
  change tropical (cherry (s-t) (H-K)) (cherry 0 0) = _
  simpa only [add_zero, hconst, tropical_cherries] using hshift.symm

theorem hilbert_scale_self (p : I → ℝ) (hp : ∀ i, 0 < p i) (c : ℝ) (hc : 0 < c) :
    hilbert p (fun i => c*p i)=0 := by
  apply (spread_zero_iff _).mpr
  intro i j
  simp only [Real.log_mul (ne_of_gt hc) (ne_of_gt (hp i)),
    Real.log_mul (ne_of_gt hc) (ne_of_gt (hp j))]
  ring

end EvolutionaryDistortion
