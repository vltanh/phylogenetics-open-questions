module

public import ComparableLadder.Prune

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

namespace Relabel
variable (E : N.Relabel M f)
include E

theorem back : M.Relabel N f.symm := by
  refine ⟨E.leafSet.symm,?_,?_,?_⟩
  · intro i hi
    rw [← E.leafSet] at hi
    exact f.symm_apply_eq.mpr (E.fixes i hi).symm
  · exact f.symm_apply_eq.mpr E.start.symm
  intro i j
  rw [E.graph,f.apply_symm_apply,f.apply_symm_apply]

theorem route {S : Set ℕ} (h : N.path S x y) : M.path (f '' S) (f x) (f y) := by
  induction h with
  | refl h => exact .refl (Set.mem_image_of_mem f h)
  | step _ e h ih => exact ih.step ((E.graph _ _).mp e) (Set.mem_image_of_mem f h)

theorem carry (h : N.visible x y) : M.visible (f x) (f y) := by
  intro S g
  have u := E.back.route g
  rw [show f.symm M.root = N.root from E.back.start,f.symm_apply_apply] at u
  obtain ⟨v,hv,he⟩ := h _ u
  rw [← he,f.apply_symm_apply]
  exact hv

theorem seen (x : ℕ) : M.zone (f x) = N.zone x := by
  ext i
  rw [zone_iff,zone_iff,← E.leafSet]
  by_cases hx : i ∈ N.X
  · have he := E.fixes i hx
    constructor
    · rintro ⟨hi,hv⟩
      have hg := E.back.carry hv
      rw [f.symm_apply_apply,show f.symm i = i from f.symm_apply_eq.mpr he.symm] at hg
      exact ⟨hi,hg⟩
    exact fun h => ⟨h.1,he ▸ E.carry h.2⟩
  simp [hx]

theorem clean (h : N.Clear x) : M.Clear (f x) := by
  have hr (z : ℕ) (hn : ¬ N.retic z) : ¬ M.retic (f z) := by
    rintro ⟨i,j,ei,ej,he⟩
    have u := (E.back.graph _ _).mp ei
    have v := (E.back.graph _ _).mp ej
    rw [f.symm_apply_apply] at u v
    exact hn ⟨_,_,u,v,fun h => he (f.symm.injective h)⟩
  refine ⟨hr _ h.1,?_⟩
  intro y e
  obtain ⟨v,rfl⟩ := f.surjective y
  exact hr v (h.2 v ((E.graph _ _).mpr e))

theorem inactive (h : N.blocked x) : M.blocked (f x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hx
    rw [← E.leafSet] at hx
    have he := f.injective (E.fixes _ hx)
    exact h.1 (he ▸ hx)
  · exact fun he => h.2.1 (f.injective (he.trans E.start.symm))
  · intro i e
    obtain ⟨j,rfl⟩ := f.surjective i
    exact h.2.2.1 j ((E.graph _ _).mpr e)
  intro i e
  obtain ⟨j,rfl⟩ := f.surjective i
  exact h.2.2.2 j ((E.graph _ _).mpr e)

theorem pin (hx : N.blocked x) (hy : M.blocked y) :
    ∃ g : ℕ ≃ ℕ, N.Relabel M g ∧ g x = y ∧ ∀ i, i ≠ x → f i ≠ y → g i = f i := by
  let g := f.trans (Equiv.swap (f x) y)
  have fix (i : ℕ) (hn : i ≠ x) (hk : f i ≠ y) : g i = f i :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hn (f.injective h)) hk
  have act (i : ℕ) (hu : ¬ M.blocked (f i)) : g i = f i :=
    fix i (fun he => hu (he.symm ▸ E.inactive hx)) (fun he => hu (he.symm ▸ hy))
  refine ⟨g,⟨E.leafSet,?_,?_,?_⟩,Equiv.swap_apply_left _ _,fix⟩
  · intro i hi
    have h := E.fixes i hi
    exact (act i (fun k => k.1 (h.symm ▸ (E.leafSet ▸ hi : i ∈ M.X)))).trans h
  · exact (act _ fun k => k.2.1 E.start).trans E.start
  intro i j
  rw [E.graph]
  constructor
  · intro h
    rw [act i (fun k => k.2.2.2 _ h),act j (fun k => k.2.2.1 _ h)]
    exact h
  intro h
  have stable (u : ℕ) (hn : ¬ M.blocked (g u)) : g u = f u := by
    apply act
    intro hh
    apply hn
    by_cases he : f u = f x
    · change M.blocked (Equiv.swap (f x) y (f u))
      rw [he,Equiv.swap_apply_left]
      exact hy
    by_cases he' : f u = y
    · change M.blocked (Equiv.swap (f x) y (f u))
      rw [he',Equiv.swap_apply_right]
      exact E.inactive hx
    rw [fix u (fun k => he (congrArg f k)) he']
    exact hh
  rwa [stable i (fun k => k.2.2.2 _ h),stable j (fun k => k.2.2.1 _ h)] at h

end Relabel

theorem Peel.dead {D : Set ℕ} (h : N.Peel D b) (hx : x ∈ D) :
    (N.erase D b).blocked x := by
  refine ⟨fun hl => h.kept hl hx,fun he => h.keep (he ▸ hx),
    fun _ e => e.2.1 hx,fun _ e => e.1 hx⟩

end Net
end ComparableLadder
