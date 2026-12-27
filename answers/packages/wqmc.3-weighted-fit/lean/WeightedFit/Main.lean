module
public import WeightedFit.Fibre
public import WeightedFit.Score
public import WeightedFit.Balanced
public import WeightedFit.Seven
public import WeightedFit.Attachment
@[expose] public section
namespace WeightedFit

noncomputable def catSevenWeight (l : Seven) (q : Fin 35) : ℝ :=
  localQuartetWeight (catSevenI l q) (catSevenP l q)

lemma catSevenI_pos {l : Seven} (hl : PositiveSeven l) (q : Fin 35) :
    0<catSevenI l q := by
  have h7:=hl 7; have h8:=hl 8; have h9:=hl 9; have h10:=hl 10
  fin_cases q <;> simp [catSevenI] <;> positivity
lemma catSevenWeight_pos {l : Seven} (hl : PositiveSeven l) (q : Fin 35) :
    0<catSevenWeight l q := by
  unfold catSevenWeight localQuartetWeight
  have hi:=catSevenI_pos hl q
  have hp:=catSevenP_pos hl q
  positivity
lemma catSevenSame_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m) :
    catSevenSame l m ↔ ∀ q, catSevenWeight l q=catSevenWeight m q := by
  constructor
  · intro h q
    exact (ratio_eq_iff _ _ _ _ (catSevenI_pos hl q) (catSevenP_pos hl q)
      (catSevenI_pos hm q) (catSevenP_pos hm q)).2 (h q)
  · intro h q
    exact (ratio_eq_iff _ _ _ _ (catSevenI_pos hl q) (catSevenP_pos hl q)
      (catSevenI_pos hm q) (catSevenP_pos hm q)).1 (h q)
lemma homotheticSeven_same {l m : Seven} (h : HomotheticSeven l m) : catSevenSame l m := by
  obtain ⟨r,hr,h⟩ := h
  intro q
  fin_cases q <;> simp [catSevenI,catSevenP,h] <;> ring

/-- Main balanced-six characterization stated directly for the observed weights. -/
theorem balanced_weights_iff {l m : Six} (hl : Positive l) (hm : Positive m) :
    (∀ q, balWeight l q=balWeight m q) ↔ Homothetic l m := by
  constructor
  · intro h
    exact bal_rigid hl hm ((balSame_iff hl hm).2 h)
  · intro h
    exact (balSame_iff hl hm).1 (homothetic_balSame h)

/-- Main seven-caterpillar characterization stated directly for the observed weights. -/
theorem seven_weights_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m) :
    (∀ q, catSevenWeight l q=catSevenWeight m q) ↔ HomotheticSeven l m := by
  constructor
  · intro h
    exact seven_caterpillar_rigid hl hm ((catSevenSame_iff hl hm).2 h)
  · intro h
    exact (catSevenSame_iff hl hm).1 (homotheticSeven_same h)

/-- For a fixed balanced-six topology, perfect fit is exactly common metric scale. -/
theorem balanced_fit_one_iff {l m : Six} (hl : Positive l) (hm : Positive m)
    (a : Fin 15 → Fin 3) :
    weightedFit a a (balWeight l) (balWeight m)=1 ↔ Homothetic l m := by
  rw [weightedFit_one_iff a a (balWeight l) (balWeight m) (balWeight_pos hl) (balWeight_pos hm)]
  simpa using balanced_weights_iff hl hm

/-- For a fixed seven-caterpillar topology, perfect fit is exactly common metric scale. -/
theorem seven_fit_one_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m)
    (a : Fin 35 → Fin 3) :
    weightedFit a a (catSevenWeight l) (catSevenWeight m)=1 ↔ HomotheticSeven l m := by
  rw [weightedFit_one_iff a a (catSevenWeight l) (catSevenWeight m)
    (catSevenWeight_pos hl) (catSevenWeight_pos hm)]
  simpa using seven_weights_iff hl hm

end WeightedFit
