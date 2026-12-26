import EqualInputContractions.Defs

namespace EqualInputContractions

theorem star_gap (a b c : ℝ) :
    (starMass a b c).E * (starMass a b c).D -
      (starMass a b c).A * ((starMass a b c).B + (starMass a b c).C) =
      a*b*c*(1-a)*(1-b) := by
  simp only [starMass]
  ring

theorem star_positive {a b c : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1) : Good (starMass a b c) := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  rcases hc with ⟨hc0, hc1⟩
  have hna : 0 < 1-a := sub_pos.mpr ha1
  have hnb : 0 < 1-b := sub_pos.mpr hb1
  have hnc : 0 < 1-c := sub_pos.mpr hc1
  have hE : 0 < (starMass a b c).E := by
    have h0 := mul_pos (mul_pos hna hnb) hnc
    have h1 := mul_pos (mul_pos ha0 hnb) hnc
    have h2 := mul_pos (mul_pos hna hb0) hnc
    have h3 := mul_pos (mul_pos hna hnb) hc0
    dsimp [starMass]
    nlinarith
  have hgap : (starMass a b c).A * ((starMass a b c).B + (starMass a b c).C) <
      (starMass a b c).E * (starMass a b c).D := by
    have hprod := mul_pos (mul_pos (mul_pos (mul_pos ha0 hb0) hc0) hna) hnb
    have hid := star_gap a b c
    linarith
  refine ⟨?_, ?_, ?_, ?_, hE, ?_, hgap⟩
  · exact mul_pos (mul_pos ha0 hb0) hnc
  · exact mul_pos (mul_pos ha0 hc0) hnb
  · exact mul_pos (mul_pos hb0 hc0) hna
  · exact mul_pos (mul_pos ha0 hb0) hc0
  · dsimp [starMass]
    ring

theorem law_mixMass {S : Type*} [DecidableEq S] (π : S → ℝ) (p : Mix) :
    law π (mixMass p) = mixLaw π p := by
  funext i j k
  simp only [law, mixMass, mixLaw, starLaw, starMass]
  ring

theorem law_injective {S : Type*} [DecidableEq S] (π : S → ℝ)
    (i j k : S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < π i) (hj : 0 < π j) (hk : 0 < π k) : EmissionInjective π := by
  intro m n h
  have eval (a b c : S) : law π m a b c = law π n a b c :=
    congrArg (fun f => f a b c) h
  have he : m.E = n.E := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hi.ne' hj.ne') hk.ne')
    simpa only [law, if_neg hij, if_neg hik, if_neg hjk,
      if_neg (show ¬(i = j ∧ j = k) from fun h => hij h.1), mul_zero,
      zero_add] using eval i j k
  have ha : m.A = n.A := by
    apply mul_right_cancel₀ (mul_ne_zero hi.ne' hk.ne')
    have h' := eval i i k
    simp only [law, if_pos rfl, if_neg hik,
      if_neg (show ¬(i = i ∧ i = k) from fun h => hik h.2), mul_zero,
      add_zero, he] at h'
    linarith
  have hb : m.B = n.B := by
    apply mul_right_cancel₀ (mul_ne_zero hi.ne' hj.ne')
    have h' := eval i j i
    simp only [law, if_neg hij, if_pos rfl, if_neg (Ne.symm hij),
      if_neg (show ¬(i = j ∧ j = i) from fun h => hij h.1), mul_zero,
      zero_add, add_zero, he] at h'
    linarith
  have hc : m.C = n.C := by
    apply mul_right_cancel₀ (mul_ne_zero hi.ne' hj.ne')
    have h' := eval i j j
    simp only [law, if_neg hij, if_pos rfl,
      if_neg (show ¬(i = j ∧ j = j) from fun h => hij h.1), mul_zero,
      zero_add, add_zero, he] at h'
    linarith
  have hd : m.D = n.D := by
    apply mul_right_cancel₀ hi.ne'
    have h' := eval i i i
    simp only [law, if_pos rfl, and_self, ha, hb, hc, he] at h'
    linarith
  exact Mass.ext ha hb hc hd he

theorem law_injective_unequal {S : Type*} [DecidableEq S] (π : S → ℝ)
    (i j : S) (hij : i ≠ j) (hi : 0 < π i) (hj : 0 < π j)
    (hne : π i ≠ π j) : EmissionInjective π := by
  intro m n h
  have eval (a b c : S) : law π m a b c = law π n a b c :=
    congrArg (fun f => f a b c) h
  have hprod : π i * π j ≠ 0 := mul_ne_zero hi.ne' hj.ne'
  have e1 : m.C + m.E*π j = n.C + n.E*π j := by
    apply mul_right_cancel₀ hprod
    have h' := eval i j j
    simp only [law, if_neg hij, if_pos rfl,
      if_neg (show ¬(i = j ∧ j = j) from fun h => hij h.1), mul_zero,
      zero_add, add_zero] at h'
    nlinarith [h']
  have e2 : m.C + m.E*π i = n.C + n.E*π i := by
    apply mul_right_cancel₀ hprod
    have h' := eval j i i
    simp only [law, if_neg (Ne.symm hij), if_pos rfl,
      if_neg (show ¬(j = i ∧ i = i) from fun h => hij h.1.symm), mul_zero,
      zero_add, add_zero] at h'
    nlinarith [h']
  have he : m.E = n.E := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    nlinarith [e1,e2]
  have ha : m.A = n.A := by
    apply mul_right_cancel₀ hprod
    have h' := eval i i j
    simp only [law, if_pos rfl, if_neg hij,
      if_neg (show ¬(i = i ∧ i = j) from fun h => hij h.2), mul_zero,
      add_zero, he] at h'
    linarith
  have hb : m.B = n.B := by
    apply mul_right_cancel₀ hprod
    have h' := eval i j i
    simp only [law, if_neg hij, if_pos rfl, if_neg (Ne.symm hij),
      if_neg (show ¬(i = j ∧ j = i) from fun h => hij h.1), mul_zero,
      zero_add, add_zero, he] at h'
    linarith
  have hc : m.C = n.C := by rw [he] at e1; linarith
  have hd : m.D = n.D := by
    apply mul_right_cancel₀ hi.ne'
    have h' := eval i i i
    simp only [law, if_pos rfl, and_self, ha, hb, hc, he] at h'
    linarith
  exact Mass.ext ha hb hc hd he

theorem attach_mixture {S Ω : Type*} [Fintype S]
    (K : S → S → S → Ω → ℝ) (P Q : S → S → S → ℝ) (t : ℝ) :
    attach K (fun i j k => t * P i j k + (1-t) * Q i j k) =
      fun ω => t * attach K P ω + (1-t) * attach K Q ω := by
  funext ω
  simp only [attach, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

end EqualInputContractions
