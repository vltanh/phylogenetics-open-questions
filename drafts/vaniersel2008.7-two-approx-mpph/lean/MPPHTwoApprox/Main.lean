import MPPHTwoApprox.Bounds

namespace MPPHTwoApprox

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A reduced matrix resolvable by at most one haplotype has no coordinates. -/
theorem small_solution_no_columns {ι : Type*} [Fintype ι]
    {G : Finset (Genotype ι)} {H : Finset (Haplotype ι)}
    (hr : Reduced G) (hv : Resolves G H) (hh : H.card ≤ 1) :
    Fintype.card ι = 0 := by
  classical
  have hnone : ∀ i : ι, False := by
    intro i
    by_cases hH : H.Nonempty
    · obtain ⟨root, hroot⟩ := hH
      apply hr.1 i (root i)
      intro g hg
      obtain ⟨a, ha, b, hb, hab⟩ := hv g hg
      have haroot := Finset.card_le_one.mp hh a ha root hroot
      have hbroot := Finset.card_le_one.mp hh b hb root hroot
      rw [← hab, haroot, hbroot]
      simp [mix, mixBit]
    · apply hr.1 i false
      intro g hg
      obtain ⟨a, ha, _, _, _⟩ := hv g hg
      exact False.elim (hH ⟨a, ha⟩)
  have he : (Finset.univ : Finset ι) = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i _
    exact hnone i
  simpa using congrArg Finset.card he

variable {ι κ : Type*} [Fintype κ]
variable {G : Finset (Genotype ι)} {R : Finset (Genotype κ)}
variable {spec : ι → ColSpec κ} {rep : κ → ι} {twist : κ → Bool}

/-- Every feasible reduced solution gives the universal bound against every
original feasible comparator of size at least two. No optimum or row/column
bound is supplied as a hypothesis. -/
theorem approximation_guarantee
    (c : ColumnReduction G R spec rep twist) (hr : Reduced R)
    {Hout : Finset (Haplotype κ)} (hout : Valid R Hout)
    {Hstar : Finset (Haplotype ι)} (hstar : Valid G Hstar)
    (hstar2 : 2 ≤ Hstar.card) :
    Valid G (Hout.image (expandH spec)) ∧
      (Hout.image (expandH spec)).card ≤ 2 * Hstar.card - 2 := by
  classical
  refine ⟨valid_expand c hout, ?_⟩
  rw [card_expand c]
  have hout_bound := compatible_row_bound Hout hout.1
  let K := Hstar.image (projectH rep twist)
  have hK : Valid R K := valid_project c hstar
  have hKle : K.card ≤ Hstar.card := card_project_le rep twist Hstar
  by_cases hK2 : 2 ≤ K.card
  · have hd := reduced_column_bound R K hr hK hK2
    omega
  · have hz := small_solution_no_columns hr hK.2 (show K.card ≤ 1 by omega)
    omega

theorem one_haplotype_exact
    (c : ColumnReduction G R spec rep twist) (hr : Reduced R)
    (hG : G.Nonempty)
    {Hout : Finset (Haplotype κ)} (hout : Valid R Hout)
    {Hstar : Finset (Haplotype ι)} (hstar : Valid G Hstar)
    (hstar1 : Hstar.card = 1) :
    Valid G (Hout.image (expandH spec)) ∧
      (Hout.image (expandH spec)).card = 1 := by
  classical
  have hvalid := valid_expand c hout
  refine ⟨hvalid, ?_⟩
  let K := Hstar.image (projectH rep twist)
  have hK : Valid R K := valid_project c hstar
  have hKle : K.card ≤ 1 := by
    have hp := card_project_le rep twist Hstar
    omega
  have hz := small_solution_no_columns hr hK.2 hKle
  have hb := compatible_row_bound Hout hout.1
  have hc := card_expand c Hout
  obtain ⟨g, hg⟩ := hG
  obtain ⟨a, ha, _, _, _⟩ := hvalid.2 g hg
  have hpos : 0 < (Hout.image (expandH spec)).card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- The standard factor-two statement, including the optimum-one case. -/
theorem two_approximation
    (c : ColumnReduction G R spec rep twist) (hr : Reduced R)
    (hG : G.Nonempty)
    {Hout : Finset (Haplotype κ)} (hout : Valid R Hout)
    {Hstar : Finset (Haplotype ι)} (hstar : Valid G Hstar) :
    Valid G (Hout.image (expandH spec)) ∧
      (Hout.image (expandH spec)).card ≤ 2 * Hstar.card := by
  classical
  obtain ⟨g, hg⟩ := hG
  obtain ⟨a, ha, _, _, _⟩ := hstar.2 g hg
  have hp : 0 < Hstar.card := Finset.card_pos.mpr ⟨a, ha⟩
  by_cases h1 : Hstar.card = 1
  · obtain ⟨hv, he⟩ := one_haplotype_exact c hr ⟨g, hg⟩ hout hstar h1
    exact ⟨hv, by omega⟩
  · obtain ⟨hv, hb⟩ := approximation_guarantee c hr hout hstar (by omega)
    exact ⟨hv, by omega⟩

/-- The reduced decision instance has at most `h²` distinct genotypes and
`2h-3` coordinates whenever a solution of size at most `h ≥ 2` exists. -/
theorem kernel_bounds {ι : Type*} [Fintype ι]
    {G : Finset (Genotype ι)} {H : Finset (Haplotype ι)} {h : ℕ}
    (hr : Reduced G) (hv : Valid G H) (hbudget : H.card ≤ h) (hh : 2 ≤ h) :
    G.card ≤ h ^ 2 ∧ Fintype.card ι ≤ 2 * h - 3 ∧
      G.card * Fintype.card ι ≤ h ^ 2 * (2 * h - 3) := by
  classical
  have hrows : G.card ≤ h ^ 2 := by
    apply (genotype_card_le_square hv.2).trans
    simpa only [pow_two] using Nat.mul_le_mul hbudget hbudget
  have hcols : Fintype.card ι ≤ 2 * h - 3 := by
    by_cases hH : 2 ≤ H.card
    · have hc := reduced_column_bound G H hr hv hH
      omega
    · have hz := small_solution_no_columns hr hv.2 (show H.card ≤ 1 by omega)
      omega
  exact ⟨hrows, hcols, Nat.mul_le_mul hrows hcols⟩

end
end MPPHTwoApprox
