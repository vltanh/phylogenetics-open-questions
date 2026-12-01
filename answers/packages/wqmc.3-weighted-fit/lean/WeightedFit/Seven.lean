module
public import WeightedFit.Geometry
public import WeightedFit.Matched
public import WeightedFit.Symmetry

@[expose] public section
namespace WeightedFit

def HomotheticSeven (l m : Seven) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i, m i = r*l i

lemma catSevenP_pos {l : Seven} (h : PositiveSeven l) (q : Fin 35) :
    0 < catSevenP l q := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10
  fin_cases q <;> simp [catSevenP] <;> positivity

lemma catSevenI_submul (l m : Seven) (r : ℝ) (q : Fin 35) :
    catSevenI (fun i => m i-r*l i) q = catSevenI m q-r*catSevenI l q := by
  fin_cases q <;> simp [catSevenI] <;> ring
set_option maxHeartbeats 500000 in
lemma catSevenP_submul (l m : Seven) (r : ℝ) (q : Fin 35) :
    catSevenP (fun i => m i-r*l i) q = catSevenP m q-r*catSevenP l q := by
  fin_cases q <;> simp [catSevenP] <;> ring

lemma catSevenSame_submul {l m : Seven} (h : catSevenSame l m) (r : ℝ) :
    catSevenSame l (fun i => m i-r*l i) := by
  intro q
  rw [catSevenI_submul, catSevenP_submul]
  nlinarith [h q]

lemma deleteD_submul (l m : Seven) (r : ℝ) (i : Fin 9) :
    deleteD (fun j => m j-r*l j) i = deleteD m i-r*deleteD l i := by
  fin_cases i <;> simp [deleteD] <;> ring

lemma deleteA_submul (l m : Seven) (r : ℝ) (i : Fin 9) :
    deleteA (fun j => m j-r*l j) i = deleteA m i-r*deleteA l i := by
  fin_cases i <;> simp [deleteA] <;> ring

lemma deleteG_submul (l m : Seven) (r : ℝ) (i : Fin 9) :
    deleteG (fun j => m j-r*l j) i = deleteG m i-r*deleteG l i := by
  fin_cases i <;> simp [deleteG] <;> ring

/-- Exact inversion of the suppressed edges after deleting leaf D.
    The difference vector is arbitrary signed: no positivity is assumed for it. -/
lemma deleteD_kernel {l d : Seven} (hl : PositiveSeven l)
    (h : catSevenSame l d) (hz : ∀ i, deleteD d i=0) : ∀ i, d i=0 := by
  have d0 : d 0=0 := by simpa [deleteD] using hz 0
  have d1 : d 1=0 := by simpa [deleteD] using hz 1
  have d2 : d 2=0 := by simpa [deleteD] using hz 2
  have d4 : d 4=0 := by simpa [deleteD] using hz 3
  have d5 : d 5=0 := by simpa [deleteD] using hz 4
  have d6 : d 6=0 := by simpa [deleteD] using hz 5
  have d7 : d 7=0 := by simpa [deleteD] using hz 6
  have d10 : d 10=0 := by simpa [deleteD] using hz 8
  have hmerge : d 8+d 9=0 := by simpa [deleteD] using hz 7
  have hq := h 0
  norm_num [catSevenI, catSevenP, d0, d1, d2, d4, d5, d6, d7, d10] at hq
  have hsum : d 3+d 8=0 := hq.resolve_left (ne_of_gt (hl 7))
  have dp : d 3 = -d 8 := by linarith [hsum]
  have dotherEq : d 9 = -d 8 := by linarith [hmerge]
  have he := h 10
  norm_num [catSevenI, catSevenP, d0, d1, d2, d4, d5, d6, d7, d10, dp, dotherEq] at he
  have hcoef : 0 < catSevenP l 10+2*l 8 := by
    have hp := catSevenP_pos hl 10
    have hf := hl 8
    linarith
  have hprod : d 8*(catSevenP l 10+2*l 8)=0 := by
    change d 8 * ((l 0 + l 2 + l 3 + l 4 + l 7 + l 9) + 2 * l 8) = 0
    nlinarith only [he]
  have df : d 8=0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hcoef)
  have dpend : d 3=0 := by linarith [dp]
  have dother : d 9=0 := by linarith [dotherEq]
  intro i
  fin_cases i
  · exact d0
  · exact d1
  · exact d2
  · exact dpend
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · exact df
  · exact dother
  · exact d10

lemma homothetic_of_deleteD {l m : Seven} (hl : PositiveSeven l)
    (h : catSevenSame l m) (hcore : Homothetic (deleteD l) (deleteD m)) :
    HomotheticSeven l m := by
  obtain ⟨r, hr, hscale⟩ := hcore
  let d : Seven := fun i => m i-r*l i
  have hd : catSevenSame l d := catSevenSame_submul h r
  have hdel : ∀ i, deleteD d i=0 := by
    intro i
    change deleteD (fun j => m j-r*l j) i=0
    rw [deleteD_submul, hscale i]
    ring
  have hzero := deleteD_kernel hl hd hdel
  refine ⟨r, hr, ?_⟩
  intro i
  have he := hzero i
  dsimp [d] at he
  linarith

/-- Exact inversion of the suppressed edges after deleting leaf A.
    The difference vector is arbitrary signed: no positivity is assumed for it. -/
lemma deleteA_kernel {l d : Seven} (hl : PositiveSeven l)
    (h : catSevenSame l d) (hz : ∀ i, deleteA d i=0) : ∀ i, d i=0 := by
  have d2 : d 2=0 := by simpa [deleteA] using hz 1
  have d3 : d 3=0 := by simpa [deleteA] using hz 2
  have d4 : d 4=0 := by simpa [deleteA] using hz 3
  have d5 : d 5=0 := by simpa [deleteA] using hz 4
  have d6 : d 6=0 := by simpa [deleteA] using hz 5
  have d8 : d 8=0 := by simpa [deleteA] using hz 6
  have d9 : d 9=0 := by simpa [deleteA] using hz 7
  have d10 : d 10=0 := by simpa [deleteA] using hz 8
  have hmerge : d 1+d 7=0 := by simpa [deleteA] using hz 0
  have hq := h 10
  norm_num [catSevenI, catSevenP, d2, d3, d4, d5, d6, d8, d9, d10] at hq
  have hsum : d 0+d 7=0 := hq.resolve_left (ne_of_gt (hl 8))
  have dp : d 0 = -d 7 := by linarith [hsum]
  have dotherEq : d 1 = -d 7 := by linarith [hmerge]
  have he := h 0
  norm_num [catSevenI, catSevenP, d2, d3, d4, d5, d6, d8, d9, d10, dp, dotherEq] at he
  have hcoef : 0 < catSevenP l 0+2*l 7 := by
    have hp := catSevenP_pos hl 0
    have hf := hl 7
    linarith
  have hprod : d 7*(catSevenP l 0+2*l 7)=0 := by
    change d 7 * ((l 0 + l 1 + l 2 + l 3 + l 8) + 2 * l 7) = 0
    nlinarith only [he]
  have df : d 7=0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hcoef)
  have dpend : d 0=0 := by linarith [dp]
  have dother : d 1=0 := by linarith [dotherEq]
  intro i
  fin_cases i
  · exact dpend
  · exact dother
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact df
  · exact d8
  · exact d9
  · exact d10

lemma homothetic_of_deleteA {l m : Seven} (hl : PositiveSeven l)
    (h : catSevenSame l m) (hcore : Homothetic (deleteA l) (deleteA m)) :
    HomotheticSeven l m := by
  obtain ⟨r, hr, hscale⟩ := hcore
  let d : Seven := fun i => m i-r*l i
  have hd : catSevenSame l d := catSevenSame_submul h r
  have hdel : ∀ i, deleteA d i=0 := by
    intro i
    change deleteA (fun j => m j-r*l j) i=0
    rw [deleteA_submul, hscale i]
    ring
  have hzero := deleteA_kernel hl hd hdel
  refine ⟨r, hr, ?_⟩
  intro i
  have he := hzero i
  dsimp [d] at he
  linarith

/-- Exact inversion of the suppressed edges after deleting leaf G.
    The difference vector is arbitrary signed: no positivity is assumed for it. -/
lemma deleteG_kernel {l d : Seven} (hl : PositiveSeven l)
    (h : catSevenSame l d) (hz : ∀ i, deleteG d i=0) : ∀ i, d i=0 := by
  have d0 : d 0=0 := by simpa [deleteG] using hz 0
  have d1 : d 1=0 := by simpa [deleteG] using hz 1
  have d2 : d 2=0 := by simpa [deleteG] using hz 2
  have d3 : d 3=0 := by simpa [deleteG] using hz 3
  have d4 : d 4=0 := by simpa [deleteG] using hz 4
  have d7 : d 7=0 := by simpa [deleteG] using hz 6
  have d8 : d 8=0 := by simpa [deleteG] using hz 7
  have d9 : d 9=0 := by simpa [deleteG] using hz 8
  have hmerge : d 5+d 10=0 := by simpa [deleteG] using hz 5
  have hq := h 3
  norm_num [catSevenI, catSevenP, d0, d1, d2, d3, d4, d7, d8, d9] at hq
  have hsum : d 6+d 10=0 := hq.resolve_left (ne_of_gt (hl 7))
  have dp : d 6 = -d 10 := by linarith [hsum]
  have dotherEq : d 5 = -d 10 := by linarith [hmerge]
  have he := h 19
  norm_num [catSevenI, catSevenP, d0, d1, d2, d3, d4, d7, d8, d9, dp, dotherEq] at he
  have hcoef : 0 < catSevenP l 19+2*l 10 := by
    have hp := catSevenP_pos hl 19
    have hf := hl 10
    linarith
  have hprod : d 10*(catSevenP l 19+2*l 10)=0 := by
    change d 10 * ((l 0 + l 4 + l 5 + l 6 + l 7 + l 8 + l 9) + 2 * l 10) = 0
    nlinarith only [he]
  have df : d 10=0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hcoef)
  have dpend : d 6=0 := by linarith [dp]
  have dother : d 5=0 := by linarith [dotherEq]
  intro i
  fin_cases i
  · exact d0
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact dother
  · exact dpend
  · exact d7
  · exact d8
  · exact d9
  · exact df

lemma homothetic_of_deleteG {l m : Seven} (hl : PositiveSeven l)
    (h : catSevenSame l m) (hcore : Homothetic (deleteG l) (deleteG m)) :
    HomotheticSeven l m := by
  obtain ⟨r, hr, hscale⟩ := hcore
  let d : Seven := fun i => m i-r*l i
  have hd : catSevenSame l d := catSevenSame_submul h r
  have hdel : ∀ i, deleteG d i=0 := by
    intro i
    change deleteG (fun j => m j-r*l j) i=0
    rw [deleteG_submul, hscale i]
    ring
  have hzero := deleteG_kernel hl hd hdel
  refine ⟨r, hr, ?_⟩
  intro i
  have he := hzero i
  dsimp [d] at he
  linarith

theorem cat_rigid_chart {l m : Six} (hl : Positive l) (hm : Positive m)
    (hc : CatChartCondition l) (h : catSame l m) : Homothetic l m := by
  rcases hc with hleft | hright | hmatched
  · exact cat_rigid_left_unequal hl hm hleft h
  · exact cat_rigid_unequal hl hm hright h
  · exact cat_rigid_matched hl hm hmatched h

/-- Seven positive caterpillar taxa determine every edge length up to a common scale.
    Every one of the 35 actual quartet constraints is available to the proof. -/
theorem seven_caterpillar_rigid {l m : Seven} (hl : PositiveSeven l)
    (hm : PositiveSeven m) (h : catSevenSame l m) : HomotheticSeven l m := by
  rcases seven_chart_choice l with hd | ha | hg
  · apply homothetic_of_deleteD hl h
    exact cat_rigid_chart (deleteD_positive hl) (deleteD_positive hm) hd (deleteD_same h)
  · apply homothetic_of_deleteA hl h
    exact cat_rigid_chart (deleteA_positive hl) (deleteA_positive hm) ha (deleteA_same h)
  · apply homothetic_of_deleteG hl h
    exact cat_rigid_chart (deleteG_positive hl) (deleteG_positive hm) hg (deleteG_same h)

end WeightedFit
