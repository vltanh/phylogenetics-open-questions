import PairwiseInformation.Conditional

namespace PairwiseInformation

/-- Every integer in the exact feasible interval reconstructs a valid count vector. -/
theorem reconstruct_feasible (x : Counts) (a : ℕ)
    (hlo : x.a - min x.a (x.e / 2) ≤ a)
    (hhi : a ≤ x.a + min x.b (min x.c x.d)) :
    summary (reconstruct (summary x) a) = summary x := by
  ext <;> simp only [summary, reconstruct] <;> omega

/-- Exact interval enumeration: all candidates are valid and no filtering is needed. -/
theorem fibre_eq_interval (x : Counts) :
    fibre (summary x) =
      (Finset.Icc (x.a - min x.a (x.e / 2))
        (x.a + min x.b (min x.c x.d))).image (reconstruct (summary x)) := by
  classical
  ext y
  constructor
  · intro hy
    have hs := (mem_fibre y (summary x)).mp hy
    obtain ⟨hb, hc, hd, he⟩ := (same_summary_iff x y).mp hs.symm
    apply Finset.mem_image.mpr
    refine ⟨y.a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rw [← hs]
      exact reconstruct_summary y
  · intro hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_fibre _ _).mpr
      (reconstruct_feasible x a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2)

/-- Exact ambiguity for every individual observed fibre. -/
theorem fibre_card_exact (x : Counts) :
    (fibre (summary x)).card =
      min x.b (min x.c x.d) + min x.a (x.e / 2) + 1 := by
  rw [fibre_eq_interval]
  have hi : Function.Injective (reconstruct (summary x)) := by
    intro a b h
    exact congrArg Counts.a h
  rw [Finset.card_image_of_injective _ hi, Nat.card_Icc]
  omega

/-- The five counts are determined uniquely exactly at the two ends of feasibility. -/
theorem fibre_card_eq_one_iff (x : Counts) :
    (fibre (summary x)).card = 1 ↔
      (x.b = 0 ∨ x.c = 0 ∨ x.d = 0) ∧ (x.a = 0 ∨ x.e < 2) := by
  rw [fibre_card_exact]
  omega

/-- The exact enumeration interval is computable directly from observed distances. -/
theorem fibre_eq_summary_interval (s : Summary) (hs : ∃ x, summary x = s) :
    fibre s =
      (Finset.Icc (s.n - (s.d12 + s.d13 + s.d23) / 2)
        (s.n - max s.d12 (max s.d13 s.d23))).image (reconstruct s) := by
  obtain ⟨x, rfl⟩ := hs
  rw [fibre_eq_interval]
  have hlo : x.a - min x.a (x.e / 2) =
      (summary x).n - ((summary x).d12 + (summary x).d13 + (summary x).d23) / 2 := by
    simp only [summary]
    omega
  have hhi : x.a + min x.b (min x.c x.d) =
      (summary x).n - max (summary x).d12 (max (summary x).d13 (summary x).d23) := by
    simp only [summary]
    omega
  rw [hlo, hhi]

/-- An exact constant-size arithmetic test for feasibility of an observed summary. -/
theorem summary_feasible_iff (s : Summary) :
    (∃ x, summary x = s) ↔
      max s.d12 (max s.d13 s.d23) ≤ s.n ∧
        s.n - (s.d12 + s.d13 + s.d23) / 2 ≤
          s.n - max s.d12 (max s.d13 s.d23) := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [summary]
    omega
  · rintro ⟨hmax, hinterval⟩
    refine ⟨reconstruct s (s.n - (s.d12 + s.d13 + s.d23) / 2), ?_⟩
    ext <;> simp only [summary, reconstruct] <;> omega

/-- The number of compatible vectors is obtained directly from the summary. -/
theorem fibre_card_summary (s : Summary) (hs : ∃ x, summary x = s) :
    (fibre s).card =
      (s.n - max s.d12 (max s.d13 s.d23)) + 1 -
        (s.n - (s.d12 + s.d13 + s.d23) / 2) := by
  rw [fibre_eq_summary_interval s hs]
  have hi : Function.Injective (reconstruct s) := by
    intro a b h
    exact congrArg Counts.a h
  rw [Finset.card_image_of_injective _ hi, Nat.card_Icc]

/-- The executable interval algorithm is correct for every summary, including
infeasible input, where it returns the empty set. -/
theorem directFibre_eq_fibre (s : Summary) : directFibre s = fibre s := by
  classical
  by_cases hs : ∃ x, summary x = s
  · have hm := ((summary_feasible_iff s).mp hs).1
    rw [fibre_eq_summary_interval s hs]
    simp only [directFibre, if_pos hm]
  · have hf : fibre s = ∅ := by
      ext x
      constructor
      · intro hx
        exfalso
        exact hs ⟨x, (mem_fibre x s).mp hx⟩
      · simp
    rw [hf]
    unfold directFibre
    split_ifs with hm
    · ext x
      constructor
      · intro hx
        exfalso
        obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx
        have hb := Finset.mem_Icc.mp ha
        exact hs ((summary_feasible_iff s).mpr ⟨hm, le_trans hb.1 hb.2⟩)
      · simp
    · rfl

end PairwiseInformation
