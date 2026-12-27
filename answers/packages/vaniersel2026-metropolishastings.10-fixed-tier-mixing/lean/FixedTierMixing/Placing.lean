module

public import FixedTierMixing.SlotBounds

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} {n r : ℕ} {N : V → Finset V} {S T : Finset V}

lemma single_cover (step : SingleStep N r S T) :
    StepCover N (incidenceCap r) S T := by
  obtain ⟨place,undo,size,act⟩ := step
  refine ⟨1,le_rfl,fun x => {place x},?_,?_⟩
  · intro x hx
    exact ⟨(card_singleton _).ge,singleton_subset_iff.mpr (act x hx).2.1,
      singleton_subset_iff.mpr (act x hx).1⟩
  intro y hy
  rw [mul_one]
  refine (card_le_card ?_).trans (size y hy)
  intro x hx
  obtain ⟨h,w⟩ := mem_filter.mp hx
  rw [mem_singleton.mp w]
  exact (act x h).2.2

/-- `lem:pendant` -/
theorem pendant_cover {V : Type*} (N : V → Finset V) (n r : ℕ) (S T : Finset V)
    (hr : 0 < r) (enough : 8*r^2 ≤ n) (step : PendantStep N n r S T) :
    StepCover N (incidenceCap r) S T := by
  obtain ⟨slot,danger,witness,place,undo,wide,few,incidence,act⟩ := step
  have existsK : ∃ k : ℕ, n ≤ 16*r^2*k :=
    ⟨n,le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt (by positivity))⟩
  let k := Nat.find existsK
  have width : n ≤ 16*r^2*k := Nat.find_spec existsK
  have hk : 1 ≤ k := by
    have hn : 0 < n := (show 0 < 8*r^2 by positivity).trans_le enough
    by_contra! h
    rw [show k = 0 by omega,mul_zero] at width
    omega
  let fresh (x) := slot \ danger x
  let a (x) := (fresh x).image (place x)
  have inside (x) (hx : x ∈ S \ T) : a x ⊆ T := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (act x hx z hz).1
  have many (x) (hx : x ∈ S \ T) : k ≤ (a x).card := by
    have cap : (fresh x).card ≤ 2*r*(a x).card := by
      refine card_le_mul_card_image _ _ ?_
      intro y hy
      refine (card_le_card ?_).trans (incidence y (inside x hx hy)).1
      intro z hz
      obtain ⟨h,e⟩ := mem_filter.mp hz
      rw [← e]
      exact (act x hx z h).2.2.1
    refine Nat.find_min' existsK ?_
    calc
      n ≤ 8*r*(fresh x).card := safe_count hr enough slot _ wide (few x hx)
      _ ≤ 8*r*(2*r*(a x).card) := Nat.mul_le_mul_left _ cap
      _ = _ := by ring
  refine ⟨k,hk,a,?_,?_⟩
  · intro x hx
    refine ⟨many x hx,?_,inside x hx⟩
    intro y hy
    have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ inside x hx hy)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (act x hx z hz).2.1.resolve_left ne
  intro y hy
  refine (card_le_card ?_).trans ((incidence y hy).2.trans (branch_ratio hr enough k width))
  intro x hx
  obtain ⟨h,w⟩ := mem_filter.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp w
  exact (act x h z hz).2.2.2

/-- `lem:staging` -/
theorem staged_layers {V : Type*} (N : V → Finset V) (n r L : ℕ) (S T : Finset V)
    (plan : Staging N n r L S T) : Layers N (incidenceCap r) L S T := by
  induction L generalizing S with
  | zero =>
    obtain ⟨_,rfl,h,_⟩ := plan
    exact .done h
  | succ L ih =>
    obtain ⟨stage,rfl,last,step⟩ := plan
    refine .step (T:=stage 1) ?_ (ih (stage 1) ⟨fun i => stage (i+1),rfl,last,
      fun i hi => step (i+1) (Nat.succ_lt_succ hi)⟩)
    rcases step 0 (Nat.succ_pos _) with one|⟨positive,wide,move⟩
    · exact single_cover one
    exact pendant_cover N n r _ _ positive wide move

end FixedTierMixing.Proof
