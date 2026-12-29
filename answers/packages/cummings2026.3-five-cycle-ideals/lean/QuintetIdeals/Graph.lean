module

public import QuintetIdeals.GraphDefs
public import QuintetIdeals.Kernels

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


private lemma lift_section (e g h : Observed) (p : Observed) :
    project e g h (lift p) = p := by
  have hl : (project e g h).comp lift = RingHom.id Observed := by
    apply ringHom_ext
    · intro z
      simp [project,lift]
    intro j
    fin_cases j <;> simp [project,lift,a,b,c,d,f,k]
  exact DFunLike.congr_fun hl p

lemma graph_span (e g h F : Observed) :
    Ideal.comap (project e g h) (Ideal.span {F}) = graphSpan (project e g h) F := by
  let ρ := project e g h
  let J := Ideal.span (Set.range (fun j => X j - lift (ρ (X j))) ∪ {lift F})
  have gen (j : Fin 15) : X j - lift (ρ (X j)) ∈ J :=
    Ideal.subset_span (Set.mem_union_left _ ⟨j,rfl⟩)
  have diff (p : Affine) : p - lift (ρ p) ∈ J := by
    induction p using MvPolynomial.induction_on with
    | C z => simp [ρ,project,lift]
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact J.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul,map_mul,show p * X j - lift (ρ p) * lift (ρ (X j)) =
        X j * (p - lift (ρ p)) + lift (ρ p) * (X j - lift (ρ (X j))) by ring]
      exact J.add_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ (gen j))
  apply le_antisymm
  · intro p hp
    have hk : ρ p ∈ Ideal.span {F} := hp
    rw [Ideal.mem_span_singleton] at hk
    have hf : lift F ∈ J := Ideal.subset_span (Set.mem_union_right _ rfl)
    have hj : lift (ρ p) ∈ J := by
      obtain ⟨q,hq⟩ := hk
      rw [hq,map_mul]
      exact J.mul_mem_right _ hf
    change p ∈ J
    simpa only [sub_add_cancel] using J.add_mem (diff p) hj
  apply Ideal.span_le.mpr
  rintro u (⟨j,rfl⟩ | hu)
  · rw [SetLike.mem_coe,Ideal.mem_comap,map_sub,lift_section,sub_self]
    exact Ideal.zero_mem _
  rw [Set.mem_singleton_iff] at hu
  rw [hu,SetLike.mem_coe,Ideal.mem_comap,lift_section]
  exact Ideal.subset_span rfl

lemma graph_kernel (m : Observed →+* Parameters) (num e g h : Observed)
    (hm : isFullReducedIdeal m num) : isFullIdeal m num (project e g h) := by
  obtain ⟨F,hF,hdiv,hirr,hker⟩ := hm
  refine ⟨F,hF,hdiv,hirr,?_⟩
  change Ideal.comap _ (RingHom.ker m) = _
  rw [hker]
  exact graph_span _ _ _ _

/-- The entire affine ideal in the split affine coordinates. -/
theorem affine_pendant : isFullIdeal model0 numerator0 graph04 := by
  exact graph_kernel _ _ _ _ _ pendant_root_reduced_kernel

theorem affine_incoming : isFullIdeal model4 numerator4 graph04 := by
  exact graph_kernel _ _ _ _ _ hybrid_arc_root_reduced_kernel

theorem affine_next : isFullIdeal model5 numerator5 graph5 := by
  exact graph_kernel _ _ _ _ _ next_arc_root_reduced_kernel

end QuintetIdeals
