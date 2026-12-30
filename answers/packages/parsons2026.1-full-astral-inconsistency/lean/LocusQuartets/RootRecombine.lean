module

public import LocusQuartets.RootDaughterBallot
public import LocusQuartets.RootCopyScore

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open Kingman
open Kingman.Bounded (Continues Shows reward resolves first_pair_forces early_forces)
open scoped Classical

variable {m S n : ℕ} {d t x y : Tree} {F : Finset Tree}

/-- Tally on the physical genealogy with inherited tags. The daughter
term is the score of its own quartet, with a stem outgroup for triples. -/
theorem recombine (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m) (agg : Bool) (s : Split) :
    selectionScore (physical S) agg s (expand m S d t) =
      score (birth S) agg s t 0 1 +
      if eligible S t then selectionScore (physical S) agg s (standalone S d) else 0 := by
  rw [selectionScore_eq (expand_on hd ht),split_score hm hx hd ht]
  split
  next h =>
    have hr := realizes_standalone hm hx hy hd (of_decide_eq_true h).1
    rw [selectionScore_eq hr.on,hr.same]
  rfl

/-- The daughter contributes one vote for its displayed split to either
score, precisely when the required exterior mark is eligible. -/
theorem recombine_display (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m) (agg : Bool) (s : Split) :
    selectionScore (physical S) agg s (expand m S d t) =
      score (birth S) agg s t 0 1 +
      if eligible S t = true ∧ Shows (daughterPick S) (standalone S d) s then 1 else 0 := by
  rw [recombine hm hx hy hd ht]
  by_cases he : eligible S t = true
  · have hr := realizes_standalone hm hx hy hd (of_decide_eq_true he).1
    simp only [he,ite_true,true_and,selectionScore_eq hr.on,hr.score_display]
  · rw [ite_eq_right he,ite_eq_right (fun h => he h.1)]

theorem recombine_test (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m) {r : Split}
    (hr : Shows (daughterPick S) d r) (agg : Bool) (s : Split) (f : ℝ → ℝ) :
    selectionTest (physical S) agg .xy s f (expand m S d t) =
      let z := (score (birth S) agg .xy t 0 1 : ℝ) - score (birth S) agg s t 0 1
      if eligible S t then
        f (z + ((if r = .xy then 1 else 0) - (if r = s then 1 else 0)))
      else f z := by
  simp only [selectionTest, selectionScore_eq (expand_on hd ht),split_score hm hx hd ht]
  split
  next he =>
    have h := realizes_standalone hm hx hy hd (of_decide_eq_true he).1
    simp only [h.score_of_shows hr,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    congr 1
    ring
  · simp only [Nat.add_zero]

/-- For every completion of the first marked merger, the payoff of the
bounded pair process is the exact shift in the full score contrast. -/
theorem recombine_reward (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m)
    (h : Continues (step F x y) {d}) (hn : n ≤ 4) (p : Pair n) (hp : p ∈ pairs n)
    (hl : below (daughterPick S) x.mask = {p.1.castLE hn})
    (hr : below (daughterPick S) y.mask = {p.2.castLE hn})
    (agg : Bool) (s : Split) (f : ℝ → ℝ) :
    selectionTest (physical S) agg .xy s f (expand m S d t) =
      let z := (score (birth S) agg .xy t 0 1 : ℝ) - score (birth S) agg s t 0 1
      if eligible S t then f (z + reward s p) else f z := by
  have hs : Shows (daughterPick S) d (resolves p) :=
    (first_pair_forces hd h.completed hn p hp hl hr).mpr rfl
  exact recombine_test hm hx hy hd ht hs agg s f

/-- The first marked merger in either separate limb favors the true split. -/
theorem recombine_early (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m)
    (h : Continues (step F x y) {d})
    (hp : below (daughterPick S) x.mask ∪ below (daughterPick S) y.mask = {0,1} ∨
      below (daughterPick S) x.mask ∪ below (daughterPick S) y.mask = {2,3})
    (agg : Bool) {s : Split} (hs : s ≠ .xy) (f : ℝ → ℝ) :
    selectionTest (physical S) agg .xy s f (expand m S d t) =
      let z := (score (birth S) agg .xy t 0 1 : ℝ) - score (birth S) agg s t 0 1
      if eligible S t then f (z + 1) else f z := by
  have he : Shows (daughterPick S) d .xy := (early_forces hd h hp).mpr rfl
  simpa only [ite_true,ite_eq_right hs.symm,sub_zero] using
    recombine_test hm hx hy hd ht he agg s f

/-- If the daughter contains x,y,w, put w in the third slot and
exchange x with y as well. This double transposition fixes every split. -/
def number (S : ℕ) (i : Fin 4) :=
  if 2 ∈ lineages S then i else match i with
    | 0 => (1 : Fin 4)
    | 1 => 0
    | 2 => 3
    | _ => 2

private theorem selected_mem {i : ℕ} (hi : i ∈ lineages m) (hi' : i ≠ 4) :
    selected S i ∈ lineages (daughterMask m S) ↔ i ∈ lineages S := by
  rw [selected]
  split
  next h => rw [mem_daughter,affected_iff,and_iff_right hi',and_iff_right hi]
  next h =>
    rw [daughter_labels,iff_false_intro h,iff_false]
    intro he
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
    exact mat_ne_dau i k hk.symm

theorem numbered_slots (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hd : d.On (daughterMask m S)) :
    below (daughterPick S) d.mask =
      (Finset.univ.filter (fun i : Fin 4 => i.val < colors (birth S) 16)).image (number S) := by
  have hq : below (daughterPick S) d.mask =
      insert 0 (insert 1 ((if 2 ∈ lineages S then {2} else ∅) ∪
        (if 3 ∈ lineages S then {3} else ∅))) := by
    obtain ⟨h₀,h₁,h₂,h₃,_⟩ := slots hm
    ext i
    rw [below,Finset.mem_filter,and_iff_right (Finset.mem_univ _),hd.mask_eq]
    fin_cases i
    · change selected S 0 ∈ _ ↔ _
      rw [selected_mem h₀ (by decide),iff_true_intro hx]
      exact iff_of_true trivial (Finset.mem_insert_self _ _)
    · change selected S 1 ∈ _ ↔ _
      rw [selected_mem h₁ (by decide),iff_true_intro hy]
      exact iff_of_true trivial (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · change selected S 2 ∈ _ ↔ _
      rw [selected_mem h₂ (by decide)]
      split_ifs <;> simp_all only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,
        Finset.notMem_empty] <;> decide
    · change selected S 3 ∈ _ ↔ _
      rw [selected_mem h₃ (by decide)]
      split_ifs <;> simp_all only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,
        Finset.notMem_empty] <;> decide
  rw [hq,daughter_colors hx hy]
  unfold number
  by_cases hz : 2 ∈ lineages S <;> by_cases hw : 3 ∈ lineages S <;>
    simp only [hz,hw,ite_true,ite_false] <;> decide +kernel

private theorem number_pair (S : ℕ) : ∀ i j : Fin 4, i ≠ j →
    let a := ({number S i,number S j} : Finset (Fin 4))
    a.card = 2 ∧ (0 ∈ a ↔ partner (resolves (i,j)) ∈ a) := by
  by_cases hz : 2 ∈ lineages S <;> simp only [number,hz,ite_true,ite_false] <;> decide +kernel

/-- Canonical consecutive numbering of the marked slots works for either
choice of outgroup in the triple case. -/
theorem recombine_numbered (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hd : d.On (daughterMask m S)) (ht : t.On m)
    (h : Continues (step F x y) {d}) (hn : n ≤ 4) (p : Pair n) (hp : p ∈ pairs n)
    (hl : below (daughterPick S) x.mask = {number S (p.1.castLE hn)})
    (hr : below (daughterPick S) y.mask = {number S (p.2.castLE hn)})
    (agg : Bool) (s : Split) (f : ℝ → ℝ) :
    selectionTest (physical S) agg .xy s f (expand m S d t) =
      let z := (score (birth S) agg .xy t 0 1 : ℝ) - score (birth S) agg s t 0 1
      if eligible S t then f (z + reward s p) else f z := by
  have hs : Shows (daughterPick S) d (resolves p) := by
    refine ⟨_,h.completed,?_⟩
    rw [Displays,ordered_mask,below_union,hl,hr,Finset.singleton_union]
    have hne : p.1.castLE hn ≠ p.2.castLE hn :=
      fun he => (Finset.mem_offDiag.mp hp).2.2 (Fin.ext (congrArg (@Fin.val 4) he))
    exact number_pair S _ _ hne
  exact recombine_test hm hx hy hd ht hs agg s f

end LocusQuartets.Root.Birth
