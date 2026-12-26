module
public import PhaseObstructions.Branch
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

def slot (A : Matrix R m) (r : R) (j : Fin m) : Prop :=
  wide A r ∧ j ∈ heterozygous A r ∧ ¬∀ i ∈ heterozygous A r, j ≤ i

theorem slots (A : Matrix R m) (r : R) :
    (univ.filter (slot A r)).card = if wide A r then (heterozygous A r).card - 1 else 0 := by
  by_cases hw : wide A r
  · have hp : (heterozygous A r).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) hw)
    let a := (heterozygous A r).min' hp
    have ha : a ∈ heterozygous A r := min'_mem _ _
    have h : univ.filter (slot A r) = (heterozygous A r).erase a := by
      ext j
      simp only [mem_filter, mem_univ, true_and, slot, hw, mem_erase]
      constructor
      · rintro ⟨hj,h⟩
        exact ⟨fun he => h (by rw [he]; exact fun i hi => min'_le _ _ hi),hj⟩
      rintro ⟨hne,hj⟩
      exact ⟨hj,fun hl => hne (le_antisymm (hl _ ha) (min'_le _ _ hj))⟩
    rw [h,card_erase_of_mem ha,ite_eq_left hw]
  · simp [slot,hw]

variable [Fintype R]

theorem plan_count [DecidableEq R] (A : Matrix R m) : (plans A).card = 2 ^ freeBits A := by
  let choices (r : R) (j : Fin m) : Finset Bool := if slot A r j then univ else {false}
  have hp : plans A = Fintype.piFinset fun r => Fintype.piFinset (choices r) := by
    ext P
    simp only [plans,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro j
    by_cases hs : slot A r j
    · simp only [choices,ite_eq_left hs,mem_univ,iff_true]
      intro hh
      exact False.elim (hs.2.2 ((hh.resolve_left (not_not.mpr hs.1)).resolve_left
        (not_not.mpr hs.2.1)))
    · have hh : ¬wide A r ∨ j ∉ heterozygous A r ∨ ∀ i ∈ heterozygous A r, j ≤ i := by
        by_contra h
        simp only [not_or,not_not] at h
        exact hs h
      simp only [choices,ite_eq_right hs,mem_singleton,hh,true_implies]
  rw [hp,Fintype.card_piFinset,freeBits,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.card_piFinset, ← slots]
  have he (j : Fin m) : (choices r j).card = if slot A r j then 2 else 1 := by
    by_cases h : slot A r j <;> simp [choices,h]
  simp_rw [he]
  rw [← prod_filter,prod_const]

omit [Fintype R] in
theorem flip_obs (b : Bool) (hi : A r i = none → Q r i = (P r i ^^ b))
    (hj : A r j = none → Q r j = (P r j ^^ b)) {g : Bool × Bool} :
    observed A Q r i j g → observed A P r i j g := by
  by_cases h : A r i ≠ none ∨ A r j ≠ none
  · exact static_obs h
  push Not at h
  rw [diag_obs h.1 h.2,diag_obs h.1 h.2,hi h.1,hj h.2]
  have he : ((P r i ^^ b) ^^ (P r j ^^ b)) = (P r i ^^ P r j) := by
    cases P r i <;> cases P r j <;> cases b <;> rfl
  rw [he]
  exact id

theorem normalize [DecidableEq R] (h : fitsPhase rooted A U P) : ∃ Q ∈ plans A, clean rooted A U Q := by
  let b (r : R) : Bool := if h : (heterozygous A r).Nonempty then
    P r ((heterozygous A r).min' h) else false
  let Q : Phase R m := fun r i => if wide A r ∧ i ∈ heterozygous A r then P r i ^^ b r else false
  refine ⟨Q,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro r j hj
    by_cases h' : wide A r ∧ j ∈ heterozygous A r
    · have hm := (hj.resolve_left (not_not.mpr h'.1)).resolve_left (not_not.mpr h'.2)
      have hn : (heterozygous A r).Nonempty := ⟨j,h'.2⟩
      have he : (heterozygous A r).min' hn = j :=
        le_antisymm (min'_le _ _ h'.2) (hm _ (min'_mem _ _))
      simp [Q,h',b,hn,he]
    · simp only [Q,ite_eq_right h']
  · intro i j hij
    obtain ⟨g,hg⟩ := h i j hij
    refine ⟨g,?_⟩
    rintro (ha|⟨r,hr,hw,ho⟩)
    · exact hg (.inl ha)
    apply hg
    refine .inr ⟨r,hr,?_⟩
    rcases hw with hw|hs
    · exact flip_obs (b r) (fun hi => by simp [Q,hw,hi]) (fun hj => by simp [Q,hw,hj]) ho
    exact static_obs (by simpa only [Option.isSome_iff_ne_none] using hs) ho

theorem budget_algorithm [DecidableEq R] (rooted : Bool) (A : Matrix R m) (k : ℕ) :
    (∃ P ∈ plans A, search rooted A P k Finset.univ) ↔
      ∃ D : Finset R, D.card ≤ k ∧ fits rooted A (Finset.univ \ D) := by
  constructor
  · rintro ⟨P,_,hp⟩
    obtain ⟨D,hd,hc⟩ := (search_spec k).mp hp
    obtain ⟨Q,_,hq⟩ := (forced_criterion _ _ _ _).mp hc
    exact ⟨D,hd,Q,hq⟩
  · rintro ⟨D,hd,P,hp⟩
    obtain ⟨Q,hq,hc⟩ := normalize hp
    exact ⟨Q,hq,(search_spec k).mpr ⟨D,hd,hc⟩⟩

end PhaseObstructions
