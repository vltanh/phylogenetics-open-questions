module
public import StarBias.Defs

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

/-- Canonical tree indices are genuine distinct topologies. -/
theorem quartet_distinct : Function.Injective (fun g => properClades (quartet g)) := by
  decide

/-- Each possible two-step UPGMA history produces exactly one enumerated topology. -/
theorem output_complete : ∀ p : Fin 6, ∀ q : Fin 3,
    ∃! t : Fin 15, «matches» p q t = true := by
  simp only [ExistsUnique]
  decide +kernel

/-- The rational and real implementations agree exactly. -/
theorem kernel_cast (a : ℚ) (g h t : Fin 15) :
    kernel (a : ℝ) g h t = (kernelQ a g h t : ℝ) := by
  have hmin {n : ℕ} (f : Fin n → Affine) :
      minR (fun i => evalR (f i) (a : ℝ)) = minQ (fun i => evalQ (f i) a) := by
    classical
    ext i
    simp only [minR, minQ, Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'
    intro j
    change ((f i).1 : ℝ) + ((f i).2 : ℝ) * (a : ℝ) ≤
        ((f j).1 : ℝ) + ((f j).2 : ℝ) * (a : ℝ) ↔ _
    norm_cast
  have ht {n : ℕ} (M : Finset (Fin n)) (i : Fin n) :
      tieR M i = (tieQ M i : ℝ) := by
    by_cases hi : i ∈ M
    · simp only [tieR,tieQ,if_pos hi]
      push_cast <;> rfl
    · simp [tieR,tieQ,hi]
  simp only [kernel, kernelQ, hmin,ht]
  push_cast [apply_ite]
  rfl

/-- No pair of cluster-score forms crosses inside any of the five refined intervals.
The universal statement is a finite exact rational computation, including every possible first
merge, not an assumption about the merge selected by a numerical run. -/
theorem refined_certificates : ∀ r : Fin 5, ∀ g h : Fin 15,
    (∀ p q : Fin 6, NoCross (lower r) (upper r) (firstForm g h p) (firstForm g h q)) ∧
    (∀ p : Fin 6, ∀ i j : Fin 3,
      NoCross (lower r) (upper r) (secondForm g h p i) (secondForm g h p j)) := by
  simp only [NoCross]
  intro r
  fin_cases r <;> decide +kernel

private theorem kernelQ_eq_of_minima {a b : ℚ} {g h : Fin 15}
    (hfirst : minQ (fun z => evalQ (firstForm g h z) a) =
      minQ (fun z => evalQ (firstForm g h z) b))
    (hsecond : ∀ p ∈ minQ (fun z => evalQ (firstForm g h z) b),
      minQ (fun z => evalQ (secondForm g h p z) a) =
        minQ (fun z => evalQ (secondForm g h p z) b))
    (t : Fin 15) : kernelQ a g h t = kernelQ b g h t := by
  unfold kernelQ
  rw [hfirst]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ minQ (fun z => evalQ (firstForm g h z) b)
  · rw [hsecond p hp]
  · simp [tieQ, hp]

/-- Extraneous comparison breakpoints do not change the UPGMA output distribution. -/
theorem refined_representatives : ∀ r : Fin 5, ∀ g h t : Fin 15,
    kernelQ ((lower r + upper r)/2) g h t =
      kernelQ (representative (refinedClass r)) g h t := by
  have hminima : ∀ r : Fin 5, ∀ g h : Fin 15,
      minQ (fun z => evalQ (firstForm g h z) ((lower r + upper r)/2)) =
        minQ (fun z => evalQ (firstForm g h z) (representative (refinedClass r))) ∧
      ∀ p ∈ minQ (fun z => evalQ (firstForm g h z) (representative (refinedClass r))),
        minQ (fun z => evalQ (secondForm g h p z) ((lower r + upper r)/2)) =
          minQ (fun z => evalQ (secondForm g h p z) (representative (refinedClass r))) := by
    intro r
    fin_cases r <;> decide +kernel
  intro r g h t
  exact kernelQ_eq_of_minima (hminima r g h).1 (hminima r g h).2 t

theorem third_point : ∀ g h t : Fin 15,
    kernelQ (1/3) g h t = kernelQ (representative 1) g h t := by
  have hminima : ∀ g h : Fin 15,
      minQ (fun z => evalQ (firstForm g h z) (1/3)) =
        minQ (fun z => evalQ (firstForm g h z) (representative 1)) ∧
      ∀ p ∈ minQ (fun z => evalQ (firstForm g h z) (representative 1)),
        minQ (fun z => evalQ (secondForm g h p z) (1/3)) =
          minQ (fun z => evalQ (secondForm g h p z) (representative 1)) := by
    decide +kernel
  intro g h t
  exact kernelQ_eq_of_minima (hminima g h).1 (hminima g h).2 t

private theorem minQ_nonempty {n : ℕ} (i : Fin n) (s : Fin n → ℚ) :
    (minQ s).Nonempty := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Finset.univ s ⟨i, Finset.mem_univ i⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, fun k => hmin k (Finset.mem_univ k)⟩⟩

private theorem sum_tieQ {n : ℕ} (M : Finset (Fin n)) (hne : M.Nonempty) :
    ∑ i, tieQ M i = 1 := by
  unfold tieQ
  rw [Finset.sum_ite_mem]
  simp [Nat.ne_of_gt (Finset.card_pos.mpr hne)]

private theorem tieQ_nonneg {n : ℕ} (M : Finset (Fin n)) (i : Fin n) :
    0 ≤ tieQ M i := by
  unfold tieQ
  split <;> positivity

private theorem sum_match (p : Fin 6) (q : Fin 3) :
    ∑ t : Fin 15, (if «matches» p q t then (1 : ℚ) else 0) = 1 := by
  obtain ⟨t, ht, huniq⟩ := output_complete p q
  rw [Finset.sum_eq_single t]
  · simp [ht]
  · intro t' _ hne
    have hn : «matches» p q t' ≠ true := fun he => hne (huniq t' he)
    simp [hn]
  · simp

/-- Each representative gives a probability distribution on rooted output topologies. -/
theorem representative_kernel_probability : ∀ c : Fin 7, ∀ g h : Fin 15,
    (∀ t : Fin 15, 0 ≤ kernelQ (representative c) g h t) ∧
      (∑ t : Fin 15, kernelQ (representative c) g h t) = 1 := by
  intro c g h
  constructor
  · intro t
    unfold kernelQ
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg (tieQ_nonneg _ _)
    apply Finset.sum_nonneg
    intro q _
    exact mul_nonneg (tieQ_nonneg _ _) (by split <;> positivity)
  · unfold kernelQ
    rw [Finset.sum_comm]
    let first := minQ (fun z => evalQ (firstForm g h z) (representative c))
    let second (p : Fin 6) := minQ (fun z => evalQ (secondForm g h p z) (representative c))
    change (∑ p : Fin 6, ∑ t : Fin 15, tieQ first p *
      ∑ q : Fin 3, tieQ (second p) q * (if «matches» p q t then 1 else 0)) = 1
    refine Eq.trans ?_ (sum_tieQ first (minQ_nonempty 0 _))
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_match, mul_one]
    rw [sum_tieQ (second p) (minQ_nonempty 0 _), mul_one]

/-- All seven classes differ as input-to-output kernels. -/
theorem representative_kernels_distinct :
    Function.Injective (fun c : Fin 7 => kernelQ (representative c)) := by
  let signature (c : Fin 7) :=
    (kernelQ (representative c) 0 13 0, kernelQ (representative c) 0 5 0,
      kernelQ (representative c) 0 2 0)
  have hinj : Function.Injective signature := by decide +kernel
  intro c d h
  apply hinj
  exact congrArg (fun f : Fin 15 → Fin 15 → Fin 15 → ℚ => (f 0 13 0, f 0 5 0, f 0 2 0)) h

end StarBias
