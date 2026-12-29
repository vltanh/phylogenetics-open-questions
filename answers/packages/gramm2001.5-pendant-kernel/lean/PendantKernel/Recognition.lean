module
public import PendantKernel.TreeBasics
@[expose] public section
namespace PendantKernel

theorem certified_candidate (V M : Finset Nat) (Q : Table) (R : Tree)
    (good : Certified V M Q R) :
    ∃ o ∈ V\M, ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ candidate V Q o a b = M := by
  classical
  rcases good with ⟨hsub, hcard, hR, hinside, htrip, hpair, huni⟩
  obtain ⟨o, hoV, hoM⟩ := Finset.exists_of_ssubset hsub
  have ho : o ∈ V\M := Finset.mem_sdiff.mpr ⟨hoV, hoM⟩
  obtain ⟨a, ha, b, hb, hab, cross⟩ := root_pair M R hR hcard
  refine ⟨o, ho, a, ha, b, hb, hab, ?_⟩
  ext x
  rw [candidate]
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · have hxb : x = b := Finset.mem_singleton.mp hx
        exact hxb ▸ hb
    · obtain ⟨⟨hxV, hxNot⟩, notsame⟩ := by
        simpa only [Finset.mem_filter, Finset.mem_sdiff] using hx
      by_contra hxM
      have xo : x ≠ o := by intro h; subst x; exact hxNot (by simp)
      have eqset : ({o,a,b,x} : Finset Nat) = {a,b,o,x} := by
        ext y; simp [or_comm, or_left_comm, or_assoc]
      have paired := hpair a ha b hb hab o ho x (Finset.mem_sdiff.mpr ⟨hxV,hxM⟩) xo.symm
      apply notsame
      simpa only [eqset] using paired
  · intro hx
    by_cases hxa : x = a
    · subst x; exact Finset.mem_union_left _ (by simp)
    by_cases hxb : x = b
    · subst x; exact Finset.mem_union_left _ (by simp)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    have xno : x ≠ o := by intro h; subst x; exact hoM hx
    refine ⟨Finset.mem_sdiff.mpr ⟨hsub.le hx, by simp [xno,hxa,hxb]⟩, ?_⟩
    have distinct : ([a,b,x] : List Nat).Nodup := by
      simp [hab, hxa, hxb, Ne.symm hxa, Ne.symm hxb]
    have ns : ¬same Q {a,b,x,o} a b := by
      rw [htrip a ha b hb x hx distinct o ho, cross x hx]
      decide
    have eqset : ({o,a,b,x} : Finset Nat) = {a,b,x,o} := by
      ext y; simp [or_comm, or_left_comm, or_assoc]
    simpa only [eqset] using ns

end PendantKernel
