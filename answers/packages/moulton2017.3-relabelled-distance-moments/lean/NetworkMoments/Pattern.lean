module

public import NetworkMoments.RowDefs

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section

theorem extend_pattern {α J : Type*} [Finite J] (f g : J → α)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ e : Equiv.Perm α, ∀ i, e (f i) = g i := by
  classical
  have : Finite (Set.range f) :=
    Finite.of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  choose r hr using (show ∀ x : Set.range f, ∃ j, f j = x.val from fun x => x.property)
  have hinj : Function.Injective (g ∘ r) := by
    intro x y he
    exact Subtype.ext ((hr x).symm.trans (((h (r x) (r y)).mpr he).trans (hr y)))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Subtype.val (g ∘ r)
    Subtype.val_injective hinj
  exact ⟨e, fun i => (he ⟨f i,i,rfl⟩).trans ((h _ i).mp (hr ⟨f i,i,rfl⟩))⟩

theorem mask_iff {α I : Type*} [Fintype I] [DecidableEq α]
    (u v w z : I → α) (hu : Function.Injective u) (hv : Function.Injective v)
    (hw : Function.Injective w) (hz : Function.Injective z) :
    coincidence (u,v) = coincidence (w,z) ↔
      ∃ e : Equiv.Perm α, (∀ i, e (u i) = w i) ∧ (∀ j, e (v j) = z j) := by
  constructor
  · intro h
    have hcross (i j : I) : u i = v j ↔ w i = z j := by
      simpa [coincidence] using (Finset.ext_iff.mp h (i,j))
    have hpattern (a b : I ⊕ I) :
        Sum.elim u v a = Sum.elim u v b ↔ Sum.elim w z a = Sum.elim w z b := by
      cases a with
      | inl i =>
        cases b with
        | inl j => exact hu.eq_iff.trans hw.eq_iff.symm
        | inr j => exact hcross i j
      | inr i =>
        cases b with
        | inl j => exact eq_comm.trans ((hcross j i).trans eq_comm)
        | inr j => exact hv.eq_iff.trans hz.eq_iff.symm
    obtain ⟨e,he⟩ := extend_pattern _ _ hpattern
    exact ⟨e,fun i => he (.inl i),fun j => he (.inr j)⟩
  · rintro ⟨e, he, hf⟩
    ext ⟨i,j⟩
    simp [coincidence, ← he, ← hf]

end
end NetworkMoments
