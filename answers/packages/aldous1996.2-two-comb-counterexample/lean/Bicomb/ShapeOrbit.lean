module

public import Bicomb.ShapeCongr
public import Bicomb.OrderMap

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

theorem history_iff_represents (x : Labels) (h : Hierarchy) :
    (∃ w ∈ histories x, tree w = h) ↔ ∃ l r, Represents x h l r := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨l, r, rfl, hn, hm, hd, hu⟩ := history_arms hw
    exact ⟨l, r, hn, hm, hd, hu, (tree_markedWord l r).symm⟩
  · rintro ⟨l, r, hn, hm, hd, hu, hh⟩
    exact ⟨markedWord l r, markedWord_mem_histories.mpr ⟨hn, hm, hd, hu⟩,
      (tree_markedWord l r).trans hh⟩

namespace Represents

variable {x : Labels} {h g : Hierarchy} {l r l' r' : List ℕ}

theorem of_comb (hn : l.Nodup) (hx : l.toFinset = x) (hl : l ≠ []) :
    Represents x (comb l) l [] := by
  refine ⟨hn, by simp, by simp, by simpa, ?_⟩
  have hempty : comb [] = ∅ := by simp [comb]
  simp [arms, fork, hempty, Finset.insert_eq_of_mem (binary_root (binary_comb hn hl))]

theorem comb_of_short_arm (hr : Represents x h l r) (hx : x.Nonempty)
    (hs : r.length ≤ 1) : Represents x h (l ++ r) [] := by
  have hu : (l ++ r).toFinset = x := List.toFinset_append.trans hr.2.2.2.1
  have hne : l ++ r ≠ [] := by
    intro he
    rw [he] at hu
    exact hx.ne_empty hu.symm
  suffices hcomb : comb (l ++ r) = h by
    exact hcomb ▸ of_comb hr.append_nodup hu hne
  rcases Nat.eq_zero_or_pos r.length with hz | hp
  · have hnil := List.eq_nil_of_length_eq_zero hz
    subst r
    simp only [List.append_nil] at hne ⊢
    exact (of_comb hr.1 rfl hne).2.2.2.2.symm.trans hr.2.2.2.2
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (by omega : r.length = 1)
  by_cases hnil : l = []
  · subst l
    rw [← hr.2.2.2.2]
    simp [arms, fork, comb]
  rw [comb_append_leaf hnil, ← hr.2.2.2.2]
  simp [arms, comb]

theorem single_arm (hr : Represents x h l r) (hx : x.Nonempty) (hb : ¬ branching x h) :
    ∃ xs, Represents x h xs [] := by
  rw [branching_iff hr] at hb
  by_cases hshort : r.length ≤ 1
  · exact ⟨_, hr.comb_of_short_arm hx hshort⟩
  · exact ⟨_, hr.swap.comb_of_short_arm hx (by omega)⟩

theorem map_lists {u v : List ℕ} (hu : u.Nodup) (hv : v.Nodup) (hc : u.length = v.length) :
    ∃ σ : Equiv.Perm ℕ, u.map σ = v := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair u.get (v.get ∘ Fin.cast hc)
    (List.nodup_iff_injective_get.mp hu)
    ((List.nodup_iff_injective_get.mp hv).comp (Fin.cast_injective hc))
  refine ⟨σ, List.ext_getElem (by simpa) ?_⟩
  intro i hi hj
  rw [List.getElem_map]
  exact hσ ⟨i, by simpa using hi⟩

/-- Two bicombs with equal ordered arm lengths are related by a permutation of their labels. -/
theorem same_size (hh : Represents x h l r) (hg : Represents x g l' r')
    (he : l.length = l'.length) :
    ∃ σ : Equiv.Perm ℕ, x.image σ = x ∧ h.image (Finset.image σ) = g := by
  have hs : (l ++ r).length = (l' ++ r').length := by
    rw [List.length_append, List.length_append, ← hh.size, ← hg.size]
  obtain ⟨σ, hσ⟩ := map_lists hh.append_nodup hg.append_nodup hs
  refine ⟨σ, ?_, ?_⟩
  · have e := congrArg List.toFinset hσ
    rwa [List.toFinset_map, List.toFinset_append, List.toFinset_append, hh.2.2.2.1,
      hg.2.2.2.1] at e
  · rw [List.map_append] at hσ
    obtain ⟨hl, hr⟩ := List.append_inj hσ (by simpa using he)
    rw [← hh.2.2.2.2, ← arms_map, hl, hr, hg.2.2.2.2]

theorem one_orbit (hh : Represents x h l r) (hg : Represents x g l' r')
    (hx : x.Nonempty) (hb : ¬ branching x h) (hb' : ¬ branching x g) :
    ∃ σ : Equiv.Perm ℕ, x.image σ = x ∧ h.image (Finset.image σ) = g := by
  obtain ⟨u, hu⟩ := hh.single_arm hx hb
  obtain ⟨v, hv⟩ := hg.single_arm hx hb'
  exact hu.same_size hv (by simpa using hu.size.symm.trans hv.size)

theorem arm_orbit (hh : Represents x h l r) (hg : Represents x g l' r')
    (hs : 0 < sides l.length x g) :
    ∃ σ : Equiv.Perm ℕ, x.image σ = x ∧ h.image (Finset.image σ) = g := by
  by_cases hl : l'.length = l.length
  · exact hh.same_size hg hl.symm
  by_cases hr : r'.length = l.length
  · exact hh.same_size hg.swap hr.symm
  simp [sides_eq hg, hl, hr] at hs

end Represents

end Bicomb
