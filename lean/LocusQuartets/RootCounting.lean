module

public import LocusQuartets.RootMarked

@[expose] public section

namespace LocusQuartets.Root

/-- Explicitly enumerate the marked quartets passing the triple test
and displaying the specified split. -/
def eligibleCopies (p : Pattern) (s : Split) (t : Tree) :=
  (copies p t.mask).filter fun u => (ballot p u t).map Prod.snd = some s

def addressOf (u : Pick) (t : Tree) :=
  ((anchor u t).map Prod.fst).getD []

/-- Per-locus equivalence classes for this split and this set of species. -/
def locusClasses (p : Pattern) (s : Split) (t : Tree) :=
  (eligibleCopies p s t).image fun u => addressOf u t

variable {p : Pattern} {s : Split} {t : Tree} {m : ℕ} {u : Pick} {a : Address}

theorem mem_eligible :
    u ∈ eligibleCopies p s t ↔ u ∈ copies p t.mask ∧ ∃ x, ballot p u t = some (x,s) := by
  simp [eligibleCopies,Option.map_eq_some_iff]

private theorem ballot_address (h : ballot p u t = some (a,s)) : addressOf u t = a := by
  rw [ballot] at h
  split at h
  · rw [addressOf,h]
    rfl
  · contradiction

theorem ballots_image (p : Pattern) (s : Split) (t : Tree) (agg : Bool) :
    ballots p agg s t 0 =
      (eligibleCopies p s t).image fun u => (addressOf u t,record agg u) := by
  ext ⟨x,y⟩
  rw [mem_ballots, Nat.or_zero, Finset.mem_image]
  constructor
  · rintro ⟨u,hu,hv,hy⟩
    exact ⟨u,mem_eligible.mpr ⟨hu,_,hv⟩,Prod.ext (ballot_address hv) hy⟩
  · rintro ⟨u,hu,he⟩
    obtain ⟨h',z,hz⟩ := mem_eligible.mp hu
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    rw [ballot_address hz] at hx
    exact ⟨u,h',hx ▸ hz,hy⟩

/-- Exclusion counts the eligible choices of copies. -/
theorem score_exclusion (ht : t.On m) :
    score p false s t 0 1 = (eligibleCopies p s t).card := by
  rw [← ballots_card ht, ballots_image]
  apply Finset.card_image_of_injective
  intro v w h
  exact Option.some.inj (Prod.mk.inj h).2

/-- Agglomeration counts their distinct anchor addresses. -/
theorem score_locus (ht : t.On m) :
    score p true s t 0 1 = (locusClasses p s t).card := by
  let g : Address → Key := fun a => (a,none)
  have hg : Function.Injective g := fun _ _ h => (Prod.mk.inj h).1
  rw [← ballots_card ht, ballots_image, ← Finset.card_image_of_injective (locusClasses p s t) hg,
    locusClasses, Finset.image_image]
  rfl

theorem score_locus_le (ht : t.On m) : score p true s t 0 1 ≤ score p false s t 0 1 := by
  rw [score_locus ht, score_exclusion ht]
  exact Finset.card_image_le

private theorem size_le (m k : ℕ) : size (m &&& k) ≤ size k := by
  rw [← lineages_card, ← lineages_card, lineages_inter]
  exact Finset.card_le_card Finset.inter_subset_right

theorem copies_bound (p : Pattern) (m : ℕ) :
    (copies p m).card ≤ size p.x * (size p.y * (size p.z * size p.w)) := by
  simp only [copies, Finset.card_product, lineages_card]
  exact Nat.mul_le_mul (size_le _ _) (Nat.mul_le_mul (size_le _ _)
    (Nat.mul_le_mul (size_le _ _) (size_le _ _)))

theorem doubles_bound (ht : t.On m) (agg : Bool) (s : Split) :
    score doubles agg s t 0 1 ≤ 4 :=
  (score_bound ht).trans ((copies_bound _ _).trans (by decide))

theorem central_bound (ht : t.On m) (agg : Bool) (s : Split) :
    score central agg s t 0 1 ≤ 4 :=
  (score_bound ht).trans ((copies_bound _ _).trans (by decide))

end LocusQuartets.Root
