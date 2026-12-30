module

public import LocusQuartets.RootMRCA

@[expose] public section

namespace LocusQuartets.Root

/-- Keep the path of the anchor for the per-locus score. For exclusion
alone, retain the chosen copies as part of the key. -/
def record (agg : Bool) (u : Pick) : Option Pick :=
  if agg then none else some u

abbrev Key := Address × Option Pick

def ballots (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e : ℕ) : Finset Key :=
  (copies p (t.mask ||| e)).biUnion fun u =>
    ((ballot p u t).toFinset.filter (fun v => v.2 = s)).image
      fun v => (v.1, record agg u)

def here (p : Pattern) (agg : Bool) (s : Split) (a b e : ℕ) : Finset Key :=
  if spec p a b && accepts p s a b (colors p e) then
    (copies p (a ||| b ||| e)).image fun u => ([],record agg u)
  else ∅

def outside (p : Pattern) (a b e : ℕ) := if spec p a b then b ||| e else e

def enter (d : Bool) (v : Key) : Key := (d :: v.1, v.2)

variable {p : Pattern} {agg : Bool} {s : Split} {t l r : Tree}
  {a b e : ℕ} {x : Address} {y : Option Pick} {u : Pick}

theorem mem_ballots :
    (x,y) ∈ ballots p agg s t e ↔
      ∃ u ∈ copies p (t.mask ||| e), ballot p u t = some (x,s) ∧ record agg u = y := by
  constructor
  · intro h
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨z,w⟩,hw,hzw⟩ := Finset.mem_image.mp hv
    obtain ⟨hm,rfl⟩ := Finset.mem_filter.mp hw
    obtain ⟨rfl,he⟩ := Prod.mk.inj hzw
    exact ⟨u,hu,Option.mem_toFinset.mp hm,he⟩
  · rintro ⟨u,hu,hv,he⟩
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr
      ⟨(x,s),Finset.mem_filter.mpr ⟨Option.mem_toFinset.mpr hv,rfl⟩,Prod.ext rfl he⟩⟩

theorem mem_here :
    (x,y) ∈ here p agg s a b e ↔
      ∃ u ∈ copies p (a ||| b ||| e),
        (spec p a b = true ∧ accepts p s a b (colors p e) = true) ∧
          x = [] ∧ record agg u = y := by
  by_cases h : spec p a b = true ∧ accepts p s a b (colors p e) = true
  · rw [here, ite_eq_left (by rw [Bool.and_eq_true]; exact h)]
    simp only [Finset.mem_image, Prod.mk.injEq, h, true_and, eq_comm (a := [])]
  · simp only [here, Bool.and_eq_true, h, ite_false]
    simp only [Finset.notMem_empty, false_and, and_false, exists_false]

theorem mem_outside (hd : Disjoint (lineages a) (lineages b))
    (he : Disjoint (lineages (a ||| b)) (lineages e)) :
    u ∈ copies p (a ||| outside p a b e) ↔
      u ∈ copies p (a ||| b ||| e) ∧ (spec p a b = true ∨ hits u b = 0) := by
  rw [lineages_union, Finset.disjoint_union_left] at he
  rw [outside]
  split
  next h => simp only [h, true_or, and_true, Nat.or_assoc]
  next h =>
    have hb : Disjoint (lineages (a ||| e)) (lineages b) := by
      rw [lineages_union, Finset.disjoint_union_left]
      exact ⟨hd,he.2.symm⟩
    rw [copies_drop hb, Nat.or_assoc, Nat.or_comm e b, ← Nat.or_assoc]
    simp only [h, Bool.false_eq_true, false_or]

private theorem accepts_here (he : Separate p (a ||| b) e)
    (hu : u ∈ copies p (a ||| b ||| e)) (hs : spec p a b = true) :
    accepts (marked u) s a b (4 - hits u (a ||| b)) = accepts p s a b (colors p e) := by
  have h : Separate p a b := spec_colors hs
  have hl := (h.combine he.union.1).selected (u := u) (by rwa [← Nat.or_assoc])
  have hr := (h.swap.combine he.union.2).selected (u := u) (by
    rwa [← Nat.or_assoc, Nat.or_comm b a])
  have hc := copies_full hu
  have htotal := he.selected hu
  have hout : 4 - hits u (a ||| b) = colors p e := by
    unfold Separate at he
    omega
  rw [hout, accepts, accepts, ← hl.1, ← hr.1, hl.2, hr.2]
  rfl

theorem mem_ballots_here (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (he : Separate p (l.mask ||| r.mask) e) :
    ([],y) ∈ ballots p agg s (.join l r) e ↔ ([],y) ∈ here p agg s l.mask r.mask e := by
  simp only [mem_ballots, Tree.mask, ballot_here hd, mem_here, true_and]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  by_cases hs : spec p l.mask r.mask = true
  · rw [accepts_here he hu hs]
  · simp only [hs, Bool.false_eq_true, false_and]

theorem mem_ballots_left {i : ℕ} (hl : l.On i)
    (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (he : Disjoint (lineages (l.mask ||| r.mask)) (lineages e)) :
    (false :: x,y) ∈ ballots p agg s (.join l r) e ↔
      (x,y) ∈ ballots p agg s l (outside p l.mask r.mask e) := by
  simp only [mem_ballots, Tree.mask, ballot_left hl hd, mem_outside hd he, and_assoc]

theorem mem_ballots_right {j : ℕ} (hr : r.On j)
    (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (he : Disjoint (lineages (l.mask ||| r.mask)) (lineages e)) :
    (true :: x,y) ∈ ballots p agg s (.join l r) e ↔
      (x,y) ∈ ballots p agg s r (outside p r.mask l.mask e) := by
  have he' : Disjoint (lineages (r.mask ||| l.mask)) (lineages e) := by
    rwa [Nat.or_comm r.mask]
  simp only [mem_ballots, Tree.mask, ballot_right hr hd, mem_outside hd.symm he',
    Nat.or_comm r.mask l.mask, spec_swap p l.mask r.mask, and_assoc]

theorem mem_enter (A : Finset Key) (d : Bool) :
    (x,y) ∈ A.image (enter d) ↔ ∃ z, (z,y) ∈ A ∧ d :: z = x := by
  constructor
  · intro h
    obtain ⟨⟨z,w⟩,hw,he⟩ := Finset.mem_image.mp h
    obtain ⟨h₁,rfl⟩ := Prod.mk.inj he
    exact ⟨z,hw,h₁⟩
  · rintro ⟨z,hz,rfl⟩
    exact Finset.mem_image.mpr ⟨_,hz,rfl⟩

theorem ballots_join {i j : ℕ} (hl : l.On i) (hr : r.On j)
    (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (he : Disjoint (lineages (l.mask ||| r.mask)) (lineages e))
    (hc : Separate p (l.mask ||| r.mask) e) :
    ballots p agg s (.join l r) e =
      here p agg s l.mask r.mask e ∪
      (ballots p agg s l (outside p l.mask r.mask e)).image (enter false) ∪
      (ballots p agg s r (outside p r.mask l.mask e)).image (enter true) := by
  ext ⟨x,y⟩
  cases x with
  | nil => simp [enter,mem_ballots_here hd hc]
  | cons d x =>
    cases d
    · simp [enter, mem_here, mem_ballots_left hl hd he]
    · simp [enter, mem_here, mem_ballots_right hr hd he]

private theorem here_disjoint (A : Finset Key) (d : Bool) :
    Disjoint (here p agg s a b e) (A.image (enter d)) := by
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ h h'
  obtain ⟨_,_,_,rfl,_⟩ := mem_here.mp h
  simp [enter] at h'

private theorem enter_inj (d : Bool) : Function.Injective (enter d) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  simpa [enter] using h

private theorem enter_disjoint (A B : Finset Key) :
    Disjoint (A.image (enter false)) (B.image (enter true)) := by
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ h h'
  obtain ⟨_,_,rfl⟩ := (mem_enter _ _).mp h
  simp [enter] at h'

theorem ballots_join_card {i j : ℕ} (hl : l.On i) (hr : r.On j)
    (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (he : Disjoint (lineages (l.mask ||| r.mask)) (lineages e))
    (hc : Separate p (l.mask ||| r.mask) e) :
    (ballots p agg s (.join l r) e).card =
      (here p agg s l.mask r.mask e).card +
      (ballots p agg s l (outside p l.mask r.mask e)).card +
      (ballots p agg s r (outside p r.mask l.mask e)).card := by
  rw [ballots_join hl hr hd he hc, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨here_disjoint _ _,enter_disjoint _ _⟩),
    Finset.card_union_of_disjoint (here_disjoint _ _),
    Finset.card_image_of_injective _ (enter_inj _),
    Finset.card_image_of_injective _ (enter_inj _)]

end LocusQuartets.Root
