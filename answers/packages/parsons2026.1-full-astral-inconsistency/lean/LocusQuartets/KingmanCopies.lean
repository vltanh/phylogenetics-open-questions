module

public import LocusQuartets.KingmanWeightedLaw

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

/-- Each physical copy is indexed by its carrier and its index within
that carrier. A valid copy must supply the specified split. -/
def admitted (p : Pattern) (m i j k : ℕ) (w : ℕ → ℕ) (s : Split) (t : Tree) :
    Finset (Σ _ : ℕ, ℕ) :=
  (carriers p m).sigma fun a =>
    if (ballot p (a,i,j,k) t).map Prod.snd = some s then Finset.range (w a) else ∅

/-- Projection to addresses identifies all copy choices with one anchor. -/
def anchorClasses (p : Pattern) (m i j k : ℕ) (w : ℕ → ℕ) (s : Split) (t : Tree) :=
  (admitted p m i j k w s t).biUnion fun v =>
    ((ballot p (v.1,i,j,k) t).map Prod.fst).toFinset

def copyScore (p : Pattern) (m i j k : ℕ) (w : ℕ → ℕ) (agg : Bool) (s : Split) (t : Tree) :=
  if agg then (anchorClasses p m i j k w s t).card else (admitted p m i j k w s t).card

variable {p : Pattern} {m i j k : ℕ} {w : ℕ → ℕ} {s : Split} {t : Tree} {x : Address}

theorem mem_admitted {v : Σ _ : ℕ, ℕ} :
    v ∈ admitted p m i j k w s t ↔ v.1 ∈ carriers p m ∧ v.2 < w v.1 ∧
      (ballot p (v.1,i,j,k) t).map Prod.snd = some s := by
  simp only [admitted, Finset.mem_sigma]
  split <;> simp_all

theorem mem_anchorClasses :
    x ∈ anchorClasses p m i j k w s t ↔
      ∃ a ∈ carriers p m, 0 < w a ∧ ballot p (a,i,j,k) t = some (x,s) := by
  rw [anchorClasses, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a,b⟩,hv,hx⟩
    obtain ⟨ha,hb,he⟩ := mem_admitted.mp hv
    refine ⟨a,ha, Nat.zero_lt_of_lt hb, ?_⟩
    simp only [Option.mem_toFinset,Option.mem_def] at hx
    dsimp only at hx he
    cases hu : ballot p (a,i,j,k) t with
    | none => simp [hu] at hx
    | some v =>
      simp only [hu, Option.map_some, Option.some.injEq] at hx he
      exact congrArg some (Prod.ext hx he)
  · rintro ⟨a,ha,hp,he⟩
    refine ⟨⟨a,0⟩, mem_admitted.mpr ⟨ha,hp,?_⟩, ?_⟩ <;> simp [he]

theorem Ordinary.mem_copy (h : Ordinary p m i j k) {u : Pick} :
    u ∈ copies p m ↔ u.1 ∈ carriers p m ∧ u.2 = (i,j,k) := by
  have one (a : ℕ) (ha : a ∈ lineages m) : lineages (m &&& 2^a) = {a} := by
    rw [lineages_inter, show lineages (2^a) = {a} by simp [lineages]]
    exact Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr ha)
  simp [copies, carriers,h.y,h.z,h.w,one i h.active.1,one j h.active.2.1,one k h.active.2.2,
    Prod.ext_iff]
  exact fun _ _ => and_congr eq_comm (and_congr eq_comm eq_comm)

theorem Ordinary.class_keys (h : Ordinary p m i j k) (ht : t.On m)
    (hw : ∀ a ∈ carriers p m, 0 < w a) :
    ballots p true s t 0 = (anchorClasses p m i j k w s t).image (fun x => (x,none)) := by
  ext ⟨x,y⟩
  rw [mem_ballots, Nat.or_zero, ht.mask_eq, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,u⟩,hu,hb,hy⟩
    obtain ⟨ha,he⟩ := h.mem_copy.mp hu
    change u = (i,j,k) at he
    subst u
    exact ⟨x, mem_anchorClasses.mpr ⟨a,ha,hw _ ha,hb⟩, Prod.ext rfl hy⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨b,hb,_,he⟩ := mem_anchorClasses.mp ha
    exact ⟨(b,i,j,k), h.mem_copy.mpr ⟨hb,rfl⟩, he, rfl⟩

/-- Counting physical copies or their distinct anchor classes gives the
weighted exclusion score or the agglomerated score on the same tree. -/
theorem Ordinary.copyScore_eq (h : Ordinary p m i j k)
    (hw : ∀ a ∈ carriers p m, 0 < w a) (agg : Bool) (s : Split) (ht : t.On m) :
    copyScore p m i j k w agg s t = weightedScore p m w agg s t := by
  cases agg
  · rw [h.weighted_votes w s ht, copyScore, ite_eq_right (by decide : ¬ false = true),
      admitted, Finset.card_sigma]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp
  · rw [copyScore, weightedScore, ite_eq_left rfl, ite_eq_left rfl,
      ← ballots_card ht, h.class_keys ht hw, Finset.card_image_of_injective]
    exact fun _ _ h => (Prod.mk.inj h).1

theorem testScores_congr {g v : Split → Tree → ℕ}
    (he : ∀ t : Tree, t.On m → ∀ s, g s t = v s t) (a b : Split) (f : ℝ → ℝ) :
    testScores m g a b f = testScores m v a b f := by
  rw [testScores,testScores]
  congr 2
  apply List.map_congr_left
  intro t ht
  have hon := shape_on (List.mem_map_of_mem (f := Prod.snd) ht)
  rw [he _ hon a,he _ hon b]

theorem Ordinary.copy_cycle (h : Ordinary p m i j k)
    (hw : ∀ a ∈ carriers p m, 0 < w a) (agg : Bool) (f : ℝ → ℝ) :
    let g := copyScore p m i j k w agg
    testScores m g .xy .xz f =
      (testScores m g .xy .xz f + testScores m g .xz .xw f + testScores m g .xw .xy f) / 3 := by
  have he (a b : Split) := testScores_congr (m := m)
    (g := copyScore p m i j k w agg) (v := weightedScore p m w agg)
    (fun _ ht s => h.copyScore_eq hw agg s ht) a b f
  simp only [he]
  exact h.weighted_cycle_law w agg f

theorem Ordinary.copy_menu {n : ℕ} (h : Ordinary p m i j k)
    (hw : ∀ a ∈ carriers p m, 0 < w a) (hn : ∑ a ∈ carriers p m, w a ≤ n+1)
    (agg : Bool) :
    ∃ d : Menu n, ∀ f, d.run f = testScores m (copyScore p m i j k w agg) .xy .xz f ∧
      d.cycle f = testScores m (copyScore p m i j k w agg) .xy .xz f := by
  have hc : (carriers p m).card ≤ ∑ a ∈ carriers p m, w a := by
    simpa using (Finset.sum_le_sum (f := fun _ => 1) (g := w) hw)
  have hb := h.weighted_report (n := n) w agg (by split; exact hc.trans hn; exact hn)
  refine cyclic_menu h.pos ?_ (h.copy_cycle hw agg)
  intro t ht s
  rw [h.copyScore_eq hw agg s ht]
  exact hb _ ht s

end LocusQuartets.Kingman
