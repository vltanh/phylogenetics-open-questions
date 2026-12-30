module

public import LocusQuartets.KingmanOrdinary
public import LocusQuartets.RootMarked

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

/-- Select one carrier of the first mark. All original duplication tags
remain in force, including conflicts with unselected carriers. -/
def select (p : Pattern) (i : ℕ) : Pattern :=
  ⟨2^i,p.y,p.z,p.w,fun a b => !(spec p a b)⟩

def carriers (p : Pattern) (m : ℕ) := lineages (m &&& p.x)

/-- For exclusion, each selected carrier votes with the multiplicity of
the copies below it, using the same genealogy for every selection. For
agglomeration the keys are anchor addresses alone. -/
def weightedScore (p : Pattern) (m : ℕ) (w : ℕ → ℕ) (agg : Bool) (s : Split) (t : Tree) : ℕ :=
  if agg then score p true s t 0 1 else
    ∑ a ∈ carriers p m, w a * score (select p a) false s t 0 1

variable {p : Pattern} {m i j k a : ℕ}

theorem carrier_mem (ha : a ∈ carriers p m) : a ∈ lineages m ∧ a ∈ lineages p.x := by
  simpa only [carriers, lineages_inter, Finset.mem_inter] using ha

theorem select_spec (ha : a ∈ lineages p.x) (b c : ℕ) :
    spec (select p a) b c = spec p b c := by
  have hsub : lineages (2^a) ⊆ lineages p.x := by simpa [lineages] using ha
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have he : (!(spec p b c)) = false := (spec_iff _ _ _).mp h |>.2.2.2.2.1
    simpa using he
  · intro h
    obtain ⟨hx,hy,hz,hw,_⟩ := (spec_iff _ _ _).mp h
    refine (spec_iff _ _ _).mpr ⟨hx.imp (fun hd => hd.mono_right hsub)
      (fun hd => hd.mono_right hsub),hy,hz,hw,?_,?_⟩
    · simp [select,h]
    · simp [select,spec_swap p b c,h]

theorem select_tags (ha : a ∈ lineages p.x) (u : Pick) (t : Tree) :
    tripleTags (select p a) u t = tripleTags p u t := by
  induction t with
  | leaf => rfl
  | join l r hl hr => simp only [tripleTags, select_spec ha,hl,hr]

theorem select_ballot (ha : a ∈ lineages p.x) (u : Pick) (t : Tree) :
    ballot (select p a) u t = ballot p u t := by
  rw [ballot, ballot, select_tags ha]

private theorem active_bit (hi : i ∈ lineages m) : lineages (m &&& 2^i) = {i} := by
  rw [lineages_inter, show lineages (2^i) = {i} by simp [lineages]]
  exact Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)

theorem Ordinary.copies_card (h : Ordinary p m i j k) :
    (copies p m).card = (carriers p m).card := by
  simp only [copies, h.y, h.z, h.w, active_bit h.active.1, active_bit h.active.2.1,
    active_bit h.active.2.2, Finset.card_product, Finset.card_singleton, mul_one, carriers]

theorem Ordinary.select_copies (h : Ordinary p m i j k) (ha : a ∈ carriers p m) :
    copies (select p a) m = {(a,i,j,k)} := by
  simp [copies,select,h.y,h.z,h.w,active_bit (carrier_mem ha).1, active_bit h.active.1,
    active_bit h.active.2.1,active_bit h.active.2.2]

/-- On a single carrier, the exclusion vote tests the triple tags and
the actual split of the chosen copies on the original tree. -/
theorem Ordinary.selected_vote (h : Ordinary p m i j k) (ha : a ∈ carriers p m)
    (s : Split) {t : Tree} (ht : t.On m) :
    score (select p a) false s t 0 1 =
      if (ballot p (a,i,j,k) t).map Prod.snd = some s then 1 else 0 := by
  rw [← ballots_card ht, ballots, Nat.or_zero, ht.mask_eq, h.select_copies ha,
    Finset.singleton_biUnion, select_ballot (carrier_mem ha).2]
  cases ballot p (a,i,j,k) t with
  | none => simp
  | some v => by_cases he : v.2 = s <;> simp [Finset.filter_singleton,he]

theorem Ordinary.weighted_votes (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (s : Split) {t : Tree} (ht : t.On m) :
    weightedScore p m w false s t =
      ∑ a ∈ carriers p m, if (ballot p (a,i,j,k) t).map Prod.snd = some s then w a else 0 := by
  rw [weightedScore, ite_eq_right (by decide : ¬ false = true)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h.selected_vote ha _ ht, mul_ite, mul_one, mul_zero]

theorem Ordinary.weighted_bound (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (agg : Bool) (s : Split) {t : Tree} (ht : t.On m) :
    weightedScore p m w agg s t ≤
      if agg then (carriers p m).card else ∑ a ∈ carriers p m, w a := by
  cases agg
  · rw [h.weighted_votes w s ht, ite_eq_right (by decide : ¬ false = true)]
    exact Finset.sum_le_sum fun _ _ => by split <;> omega
  · rw [weightedScore, ite_eq_left rfl, ite_eq_left rfl, ← h.copies_card]
    exact score_bound ht

theorem Ordinary.selected_transports (h : Ordinary p m i j k) (ha : a ∈ carriers p m) :
    Transports (rotate i j k) (select p a) (cycle (select p a)) := by
  have hm := (carrier_mem ha).2
  have hi : a ≠ i := by rintro rfl; exact h.free.1 hm
  have hj : a ≠ j := by rintro rfl; exact h.free.2.1 hm
  have hk : a ≠ k := by rintro rfl; exact h.free.2.2 hm
  refine ⟨?_,h.transports.y,h.transports.z,h.transports.w,?_⟩
  · have he : rotate i j k a = a := by simp [rotate,Equiv.swap_apply_def,hi,hj,hk]
    simp [select,cycle,permute_bit,he]
  · intro b c
    have hs := h.transports.spec b c
    rw [cycle_spec] at hs
    exact congrArg Bool.not hs

theorem Ordinary.weighted_rotate (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (agg : Bool) (s : Split) (t : Tree) :
    weightedScore p m w agg s (relabel (rotate i j k) t) =
      weightedScore p m w agg (cycleSplit s) t := by
  rw [weightedScore, weightedScore]
  split
  · rw [← cycle_score p true s, h.transports.score]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [← cycle_score (select p a) false s, (h.selected_transports ha).score]

end LocusQuartets.Kingman
