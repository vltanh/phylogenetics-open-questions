import PathCubics.Words
import PathCubics.Bridges

namespace PathCubics

/-- The column presentation uses actual path words, with no assumed equations. -/
theorem atomColumn_is_word_counts (L : ℕ) (v : Atom L) :
    atomColumn L v = ![countTransition false false (atomWord L v),
      countTransition false true (atomWord L v),
      countTransition true false (atomWord L v),
      countTransition true true (atomWord L v)] := by
  cases v with
  | inl i =>
    fin_cases i <;> simp [atomWord,atomColumn,flatWord,count_replicate]
  | inr oi =>
    obtain ⟨o,i⟩ := oi
    have h := stepWord_counts L i
    have hr := reverse_stepWord_counts L i
    fin_cases o <;> simp [atomWord,atomColumn,h.1,h.2.1,h.2.2.1,h.2.2.2,
      hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]

@[simp] theorem columnMap_single (L : ℕ) (v : Atom L) :
    columnMap L (Finsupp.single v 1) = atomColumn L v := by
  classical
  ext r
  change (∑ i : Atom L, Finsupp.single v (1 : ℕ) i * atomColumn L i r) = atomColumn L v r
  simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

@[simp] theorem parameterMap_X (K : Type*) [CommRing K] (L : ℕ) (v : Atom L) :
    parameterMap K L (MvPolynomial.X v) =
      AddMonoidAlgebra.single (atomColumn L v) (1 : K) := by
  change AddMonoidAlgebra.mapDomain (columnMap L)
      (AddMonoidAlgebra.single (Finsupp.single v 1) (1 : K)) = _
  rw [AddMonoidAlgebra.mapDomain_single,columnMap_single]

theorem equal_sum_pair_columns {L t : ℕ} (o : Fin 2) (p q : Pair L t) :
    atomColumn L (.inr (o,p.1.1)) + atomColumn L (.inr (o,p.1.2)) =
      atomColumn L (.inr (o,q.1.1)) + atomColumn L (.inr (o,q.1.2)) := by
  have hp := p.2.2
  have hq := q.2.2
  have hp₁ := p.1.1.isLt
  have hp₂ := p.1.2.isLt
  have hq₁ := q.1.1.isLt
  have hq₂ := q.1.2.isLt
  ext r
  fin_cases o <;> fin_cases r <;> simp [atomColumn] <;> omega

theorem pair_difference_lower (K : Type*) [CommRing K] [Nontrivial K]
    {L t : ℕ} (o : Fin 2) (p q : Pair L t) :
    pairPolynomial K o p - pairPolynomial K o q ∈ LowerRelations K L := by
  constructor
  · simp only [map_sub,pairPolynomial,map_mul,parameterMap_X,
      AddMonoidAlgebra.single_mul_single,one_mul]
    rw [equal_sum_pair_columns o p q,sub_self]
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    all_goals
      unfold pairPolynomial
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem slide_columns {L s : ℕ} (o : Fin 2) (b : Bridge L s) :
    atomColumn L (.inl 0) +
        (atomColumn L (.inr (o,b.1.1.1)) + atomColumn L (.inr (o,b.1.1.2))) =
      atomColumn L (.inl 1) +
        (atomColumn L (.inr (o,b.2.1.1)) + atomColumn L (.inr (o,b.2.1.2))) := by
  have hp := b.1.2.2
  have hq := b.2.2.2
  have hp₁ := b.1.1.1.isLt
  have hp₂ := b.1.1.2.isLt
  have hq₁ := b.2.1.1.isLt
  have hq₂ := b.2.1.2.isLt
  ext r
  fin_cases o <;> fin_cases r <;> simp [atomColumn] <;> omega

theorem slide_in_kernel (K : Type*) [CommRing K] {L s : ℕ}
    (o : Fin 2) (b : Bridge L s) : parameterMap K L (slide K o b) = 0 := by
  simp only [slide,pairPolynomial,map_sub,map_mul,parameterMap_X,
    AddMonoidAlgebra.single_mul_single,one_mul]
  rw [slide_columns o b,sub_self]

/-- Every overcomplete sliding move has a three-term reduction using the
selected slide and genuine equal-statistic quadrics. -/
theorem slide_reduction (K : Type*) [CommRing K] {L s : ℕ}
    (o : Fin 2) (b c : Bridge L s) :
    slide K o b =
      MvPolynomial.X (.inl 0) * (pairPolynomial K o b.1 - pairPolynomial K o c.1) +
      slide K o c +
      MvPolynomial.X (.inl 1) * (pairPolynomial K o c.2 - pairPolynomial K o b.2) := by
  unfold slide
  ring

theorem all_slides_in_selected (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) (q : CubicIndex L) (b : Bridge L q.2.val) :
    slide K q.1 b ∈ SelectedIdeal K L c := by
  have h₁ : pairPolynomial K q.1 b.1 - pairPolynomial K q.1 (c q).1 ∈
      SelectedIdeal K L c :=
    Ideal.subset_span (Or.inl (pair_difference_lower K q.1 _ _))
  have h₂ : slide K q.1 (c q) ∈ SelectedIdeal K L c :=
    Ideal.subset_span (Or.inr ⟨q,rfl⟩)
  have h₃ : pairPolynomial K q.1 (c q).2 - pairPolynomial K q.1 b.2 ∈
      SelectedIdeal K L c :=
    Ideal.subset_span (Or.inl (pair_difference_lower K q.1 _ _))
  rw [slide_reduction K q.1 b (c q)]
  exact (SelectedIdeal K L c).add_mem
    ((SelectedIdeal K L c).add_mem
      ((SelectedIdeal K L c).mul_mem_left _ h₁) h₂)
    ((SelectedIdeal K L c).mul_mem_left _ h₃)

/-- The exact polynomial presentation is unchanged after retaining just one
arbitrary cubic bridge in each indexed fibre. -/
theorem selected_ideal_eq (K : Type*) [CommRing K] [Nontrivial K]
    (L : ℕ) (c : CubicPart L) : SelectedIdeal K L c = PresentedIdeal K L := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    rcases hf with hf | ⟨q,rfl⟩
    · exact Ideal.subset_span (Or.inl hf)
    · exact Ideal.subset_span (Or.inr ⟨q,c q,rfl⟩)
  · apply Ideal.span_le.mpr
    intro f hf
    rcases hf with hf | ⟨q,b,rfl⟩
    · exact Ideal.subset_span (Or.inl hf)
    · exact all_slides_in_selected K L c q b

/-- Every relation in the presented ideal is a real invariant of its
transition-column map. The reverse inclusion is not postulated here. -/
theorem presented_ideal_le_kernel (K : Type*) [CommRing K] (L : ℕ) :
    PresentedIdeal K L ≤ RingHom.ker (parameterMap K L) := by
  apply Ideal.span_le.mpr
  intro f hf
  change f ∈ RingHom.ker (parameterMap K L)
  rw [RingHom.mem_ker]
  rcases hf with hf | ⟨q,b,rfl⟩
  · exact hf.1
  · exact slide_in_kernel K q.1 b

end PathCubics
