module

public import LocusQuartets.RootBallots

@[expose] public section

namespace LocusQuartets.Root

variable {p : Pattern} {s : Split} {agg : Bool} {a b e : ℕ}

theorem here_card (he : Separate p (a ||| b) e) :
    (here p agg s a b e).card =
      if spec p a b && accepts p s a b (colors p e) then
        if agg then 1 else choices p e * choices p a * choices p b
      else 0 := by
  rw [here]
  split
  next h =>
    rw [Bool.and_eq_true] at h
    obtain ⟨hs,ha⟩ := h
    have h' : Separate p a b := spec_colors hs
    have hc : colors p (a ||| b ||| e) = 4 := by
      have := colors_le p (a ||| b ||| e)
      simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
      unfold Separate at he h'
      omega
    have hcard := copies_card p _ hc
    cases agg
    · have hi : Function.Injective (fun u => (([], record false u) : Key)) := by
        intro u v huv
        exact Option.some.inj (Prod.mk.inj huv).2
      rw [Finset.card_image_of_injective _ hi, hcard, he.product, h'.product]
      simp only [Bool.false_eq_true, ite_false]
      ac_rfl
    · have hn := Finset.card_pos.mp (hcard.symm ▸ choices_pos p (a ||| b ||| e))
      simp only [record, ite_true, Finset.image_const hn, Finset.card_singleton]
  · rfl

private theorem outside_disjoint (hd : Disjoint (lineages a) (lineages b))
    (he : Disjoint (lineages (a ||| b)) (lineages e)) :
    Disjoint (lineages a) (lineages (outside p a b e)) := by
  rw [lineages_union, Finset.disjoint_union_left] at he
  rw [outside]
  split
  · rw [lineages_union, Finset.disjoint_union_right]
    exact ⟨hd,he.1⟩
  · exact he.1

private theorem outside_separate (hc : Separate p (a ||| b) e) :
    Separate p a (outside p a b e) := by
  rw [outside]
  split
  next hs => exact Separate.combine (spec_colors hs) hc.union.1
  next => exact hc.union.1

/-- Index votes by the address of their anchor. The external mask consists
of eligible sibling clades along the path to the current subtree. -/
theorem ballots_card_aux {t : Tree} {m : ℕ} (ht : t.On m)
    (he : Disjoint (lineages t.mask) (lineages e)) (hc : Separate p t.mask e) :
    (ballots p agg s t e).card = score p agg s t (colors p e) (choices p e) := by
  induction ht generalizing e with
  | leaf m hm =>
    simp [ballots, ballot, tripleTags, anchor, score]
    ext
    simp
  | @join m i j l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq, ← hr.mask_eq] at hd
    rw [Tree.mask] at he hc
    have he' : Disjoint (lineages (r.mask ||| l.mask)) (lineages e) := by
      rwa [Nat.or_comm]
    have hc' : Separate p (r.mask ||| l.mask) e := by rwa [Nat.or_comm]
    rw [ballots_join_card hl hr hd he hc, here_card hc,
      ihl (outside_disjoint hd he) (outside_separate hc),
      ihr (outside_disjoint hd.symm he') (outside_separate hc'), score]
    simp only [outside, spec_swap p l.mask r.mask]
    by_cases hs : spec p l.mask r.mask = true
    · simp only [hs, ite_true, Bool.true_and]
      have hel := hc.union.1
      have her := hc.union.2
      rw [hel.product,her.product]
      unfold Separate at hel her
      simp only [hel, her, Nat.add_comm (colors p e),
        Nat.mul_comm (choices p l.mask) (choices p e), Nat.mul_comm (choices p r.mask) (choices p e)]
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_and, Bool.false_eq_true, ite_false, zero_add]

theorem ballots_card {t : Tree} {m : ℕ} (ht : t.On m) :
    (ballots p agg s t 0).card = score p agg s t 0 1 := by
  have hz : colors p 0 = 0 := by simp [colors,present]
  have hc : choices p 0 = 1 := by simp [choices,show size 0 = 0 by decide]
  rw [ballots_card_aux ht (by simp) (by simp [Separate,hz]),hz,hc]

theorem score_bound {t : Tree} {m : ℕ} (ht : t.On m) :
    score p agg s t 0 1 ≤ (copies p m).card := by
  rw [← ballots_card ht, ballots, Nat.or_zero, ht.mask_eq]
  refine Finset.card_biUnion_le.trans ?_
  have h : (∑ _u ∈ copies p m, (1 : ℕ)) = (copies p m).card := by simp
  apply le_trans _ h.le
  apply Finset.sum_le_sum
  intro u _
  apply le_trans Finset.card_image_le
  apply le_trans (Finset.card_filter_le _ _)
  cases ballot p u t <;> simp


private theorem accepts_unique {s' : Split}
    (hs : accepts p s a b e = true) (hs' : accepts p s' a b e = true) : s = s' := by
  have he (i j : Split) : (i == j) = true ↔ i = j := by cases i <;> cases j <;> decide
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, he] at hs hs'
  rcases hs with ⟨_,h⟩ | ⟨_,h⟩ <;> rcases hs' with ⟨_,h'⟩ | ⟨_,h'⟩
  · exact h.symm.trans h'
  · omega
  · omega
  · exact h.symm.trans h'

private theorem split_unique_aux {t : Tree} {m : ℕ} (ht : t.On m)
    (he : Disjoint (lineages t.mask) (lineages e)) (hc : Separate p t.mask e)
    {s' : Split} {x : Address} {u v : Option Pick}
    (hu : (x,u) ∈ ballots p agg s t e) (hv : (x,v) ∈ ballots p agg s' t e) :
    s = s' := by
  induction ht generalizing e x with
  | leaf =>
    obtain ⟨_,_,h,_⟩ := mem_ballots.mp hu
    simp [ballot, anchor] at h
  | @join m i j l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq, ← hr.mask_eq] at hd
    rw [Tree.mask] at he hc
    match x with
    | [] =>
      obtain ⟨_,_,⟨_,h⟩,_⟩ := mem_here.mp ((mem_ballots_here hd hc).mp hu)
      obtain ⟨_,_,⟨_,h'⟩,_⟩ := mem_here.mp ((mem_ballots_here hd hc).mp hv)
      exact accepts_unique h h'
    | false :: z =>
      exact ihl (outside_disjoint hd he) (outside_separate hc)
        ((mem_ballots_left hl hd he).mp hu) ((mem_ballots_left hl hd he).mp hv)
    | true :: z =>
      have he' : Disjoint (lineages (r.mask ||| l.mask)) (lineages e) := by
        rwa [Nat.or_comm]
      have hc' : Separate p (r.mask ||| l.mask) e := by rwa [Nat.or_comm]
      exact ihr (outside_disjoint hd.symm he') (outside_separate hc')
        ((mem_ballots_right hr hd he).mp hu) ((mem_ballots_right hr hd he).mp hv)

/-- Any speciation-driven choices with the same anchor address have the same split. -/
theorem split_unique {t : Tree} {m : ℕ} (ht : t.On m)
    {s' : Split} {x : Address} {u v : Pick}
    (hu : u ∈ copies p m) (hv : v ∈ copies p m)
    (bu : ballot p u t = some (x,s)) (bv : ballot p v t = some (x,s')) : s = s' := by
  have hc : Separate p t.mask 0 := by simp [Separate,colors,present]
  rw [← ht.mask_eq, ← Nat.or_zero t.mask] at hu hv
  exact split_unique_aux ht (by simp) hc
    (mem_ballots.mpr ⟨u,hu,bu,show record false u = _ from rfl⟩)
    (mem_ballots.mpr ⟨v,hv,bv,rfl⟩)

end LocusQuartets.Root
