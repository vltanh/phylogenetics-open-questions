import YoungMixtures.ColorOrbits

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

variable {B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K]

theorem pattern_surjective (color : B → C) : Function.Surjective (pattern (I := I) color) := by
  rintro ⟨p,w,h⟩
  exact ⟨w, Subtype.ext h⟩

theorem atom_invariant (color : B → C) (p : Pattern (I := I) color) :
    TensorInvariant (youngGroup color) (atom (K := K) color p) := by
  intro g hg x
  simp only [atom, pattern_young_action color g hg x]

theorem flag_atom_expansion (color : B → C) (p : Pattern (I := I) color) :
    flag (K := K) color p = ∑ q ∈ Finset.univ.filter (fun q => p ≤ q), atom color q := by
  ext x
  simp [flag, atom, Finset.sum_ite, eq_comm]

/-- Finite-poset elimination: a flag equals its exact atom plus strictly coarser atoms. -/
theorem atom_from_flag (color : B → C) (p : Pattern (I := I) color) :
    atom (K := K) color p = flag color p -
      ∑ q ∈ Finset.univ.filter (fun q => p < q), atom color q := by
  ext x
  by_cases hp : p = pattern color x
  · subst p
    simp [atom, flag]
  · by_cases hle : p ≤ pattern color x
    · have hlt : p < pattern color x := lt_of_le_of_ne hle hp
      simp [atom, flag, hle, hlt, hp, Ne.symm hp, Finset.sum_ite, eq_comm]
    · have hnotlt : ¬ p < pattern color x := fun h => hle h.le
      simp [atom, flag, hle, hnotlt, hp, Ne.symm hp, Finset.sum_ite, eq_comm]

/-- This is the triangular/Möbius algorithm on the poset of realizable patterns. -/
theorem atoms_mem_of_flags_mem (color : B → C) (S : Submodule K (Tensor B I K))
    (hflag : ∀ p, flag color p ∈ S) : ∀ p, atom color p ∈ S := by
  intro p
  have hw : WellFounded ((· > ·) : Pattern (I := I) color → Pattern (I := I) color → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  induction p using hw.induction with
  | h p ih =>
      rw [atom_from_flag]
      apply S.sub_mem (hflag p)
      apply S.sum_mem
      intro q hq
      exact ih q (Finset.mem_filter.mp hq).2

/-- Every invariant tensor has an explicit expansion in disjoint orbit indicators. -/
theorem invariant_atom_expansion (color : B → C) (f : Tensor B I K)
    (hf : TensorInvariant (youngGroup color) f)
    (rep : Pattern (I := I) color → (I → B)) (hrep : ∀ p, pattern color (rep p) = p) :
    f = ∑ p, f (rep p) • atom color p := by
  ext x
  have he : f (rep (pattern color x)) = f x :=
    (invariant_iff_pattern_constant color f).mp hf _ _ (hrep _)
  simp [atom, Pi.smul_apply, smul_eq_mul, Finset.sum_ite, he]

theorem fixedSpace_le_of_flags_mem (color : B → C) (S : Submodule K (Tensor B I K))
    (hflag : ∀ p, flag color p ∈ S) : fixedSpace (youngGroup color) ≤ S := by
  intro f hf
  let rep : Pattern (I := I) color → (I → B) :=
    fun p => Classical.choose (pattern_surjective color p)
  have hrep : ∀ p, pattern color (rep p) = p :=
    fun p => Classical.choose_spec (pattern_surjective color p)
  rw [invariant_atom_expansion color f hf rep hrep]
  apply S.sum_mem
  intro p hp
  exact S.smul_mem _ (atoms_mem_of_flags_mem color S hflag p)

/-- Disjoint orbit indicators are linearly independent, giving the exact number
of free coordinates and a minimal set of coefficient-equality constraints. -/
theorem atoms_linearIndependent (color : B → C) :
    LinearIndependent K (atom (K := K) (I := I) color) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha p
  obtain ⟨x,hx⟩ := pattern_surjective color p
  have he := congrFun ha x
  simpa [atom, hx, Pi.smul_apply, smul_eq_mul, Finset.sum_ite] using he

end YoungMixtures
