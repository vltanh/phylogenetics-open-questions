module
public import ProfileEnumeration
public import TwoTips

@[expose] public section
namespace FitchExtremum.Profiles
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A uniform solver can return two immediately below the boundary. -/
theorem extremum_ge_three (a : α) (n : ℕ) (hn : 0<n) :
    3 ≤ extremum a n ↔ boundary (Fintype.card α) ≤ n := by
  have hr := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  rw [←obstruction_iff _ _ hr]
  obtain ⟨all,⟨t,hsize,_,bound⟩⟩ := sharp_extremum a n hn
  constructor
  · intro big
    refine ⟨t,hsize,?_⟩
    intro feasible
    obtain ⟨c,e,val⟩ := (singleton_iff a t 2).mpr feasible
    have := bound c e
    omega
  · rintro ⟨u,sz,bad⟩
    obtain ⟨c,e,l⟩ := all u sz
    by_contra! small
    exact bad ((singleton_iff a u 2).mp ⟨c,e,by omega⟩)

theorem extremum_plateau (a : α) {n : ℕ} (hn : 2≤n) (small : n < boundary (Fintype.card α)) :
    extremum a n=2 := by
  have hr := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  have upper := (extremum_ge_three a n (by omega)).not.mpr (Nat.not_le.mpr small)
  obtain ⟨_,⟨t,sz,⟨c,e,v⟩,_⟩⟩ := sharp_extremum a n (by omega)
  cases t with
  | tip => simp [leaves] at sz; omega
  | fork l s =>
    obtain ⟨k,hk,p⟩ := (singleton_iff a _ _).mp ⟨c,e,v.le⟩
    have := nontrivial_minimum hr p
    omega

private theorem critical_swapped (r : ℕ) (hr : 0<r) :
    Plan r (.fork (perfect ((r+1)/2)) (perfect (r/2))) 1 3 := by
  have swap {l s u k} (p : Plan r (.fork l s) u k) : Plan r (.fork s l) u k := by
    cases p with
    | left p h => exact .right p h
    | right p h => exact .left p h
    | both p q => simpa only [Nat.add_comm] using Plan.both q p
  exact swap (critical_three r hr)

theorem extremum_first (a : α) : extremum a (boundary (Fintype.card α)) = 3 := by
  let r := Fintype.card α
  have hr : 0<r := Fintype.card_pos_iff.mpr ⟨a⟩
  have hn : 0 < boundary r := by unfold boundary; positivity
  have low : 3 ≤ extremum a (boundary r) := (extremum_ge_three a _ hn).mpr le_rfl
  obtain ⟨_,⟨t,sz,_,bound⟩⟩ := sharp_extremum a (boundary r) hn
  by_cases p : NeedsThree r t
  · have tt := (first_obstruction r hr t sz).mp p
    have plan : Plan r t 1 3 := tt.elim (fun e => e.symm ▸ critical_three r hr)
      (fun e => e.symm ▸ critical_swapped r hr)
    obtain ⟨c,e,v⟩ := realize a plan {a} (Finset.mem_singleton_self _) (Finset.card_singleton _)
    exact le_antisymm ((bound c e).trans v.le) low
  · unfold NeedsThree at p
    obtain ⟨k,hk,plan⟩ := Classical.not_not.mp p
    obtain ⟨c,e,v⟩ := realize a plan {a} (Finset.mem_singleton_self _) (Finset.card_singleton _)
    have := bound c e
    omega

end FitchExtremum.Profiles
