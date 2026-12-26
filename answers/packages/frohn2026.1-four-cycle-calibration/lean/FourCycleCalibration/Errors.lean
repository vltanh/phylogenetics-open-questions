module

public import FourCycleCalibration.GlobalDefs

@[expose] public noncomputable section

open Finset

namespace FourCycleCalibration


lemma ratio_log_upper {x y η m : ℝ} (hm : 0 < m) (hx : 0 < x) (hy : m ≤ y)
    (he : 0 ≤ η) (he' : x - y ≤ η) : Real.log x - Real.log y ≤ η / m := by
  have hy' := hm.trans_le hy
  rw [← Real.log_div hx.ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy')).trans ?_
  rw [← div_self hy'.ne', ← sub_div]
  exact (div_le_div_of_nonneg_right he' hy'.le).trans (div_le_div_of_nonneg_left he hm hy)

/-- `lem:estimation` -/
theorem empirical_log_bound (Q E : Entry → ℝ) (η : ℝ)
    (he : 0 < η) (hv : 2*η < width E) (h : ∀ i, |Q i - E i| ≤ η) (i : Entry) :
    |Real.log (Q i) - Real.log (E i)| ≤ η / (width E - η) := by
  have hm : 0 < width E - η := by linarith
  obtain ⟨hl,hr⟩ := abs_sub_le_iff.mp (h i)
  have hi : width E ≤ E i := inf'_le E (mem_univ i)
  have hq : width E - η ≤ Q i := by linarith
  exact abs_sub_le_iff.mpr ⟨ratio_log_upper hm (hm.trans_le hq) (by linarith) he.le hl,
    ratio_log_upper hm (by linarith) hq he.le hr⟩

/-- `lem:estimation` -/
theorem mixed_error (a b c : DNABase) (flip : Bool) (F G : Sweep) (d : ℝ)
    (h : ∀ i j r, |F i j r - G i j r| ≤ d) :
    |mixed a b c flip F - mixed a b c flip G| ≤ 32*d := by
  have hs (i j : DNABase) : |(∑ r, F i j r) - (∑ r, G i j r)| ≤ 4*d := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := univ) (fun r _ => h i j r)).trans
    simp [show Fintype.card DNABase = 4 by decide]
  have h' (i j : DNABase) := abs_le.mp (hs i (if flip then i+j else j))
  unfold mixed delta
  apply abs_le.mpr
  constructor <;> linarith only [h' a b, h' b a, h' c c, h' 0 0, h' a a, h' b b, h' c 0, h' 0 c]

/-- `lem:estimation` -/
theorem margin_identifies {J : Type} (gap d : ℝ) (hd : 0 ≤ d) (hg : 16*d < gap)
    (S S' : Fin 3 → ℝ) (W W' : Fin 3 → J → ℝ)
    (hs : ∀ i, |S i - S' i| ≤ 3*d) (hw : ∀ i j, |W i j - W' i j| ≤ 32*d)
    (p : Profile) (hp : Margin gap p S W) (q : Profile) :
    Accepts d q S' W' ↔ q = p := by
  cases p with
  | cycle o =>
    obtain ⟨hl,hr⟩ := hp
    have h₁ (s) : 3*d < S' s := by linarith [hl s, abs_le.mp (hs s)]
    have h₂ (s) (hne : s ≠ o) : S' s < S' o := by
      linarith [hr s hne, abs_le.mp (hs s), abs_le.mp (hs o)]
    cases q with
    | cycle s =>
      constructor
      · intro h
        by_contra hn
        exact (h₂ s (by rintro rfl; contradiction)).asymm (h.2 o (by rintro rfl; contradiction))
      · rintro h
        cases h
        exact ⟨h₁,h₂⟩
    | bridge b =>
      constructor
      · exact fun h => False.elim ((h₁ b).not_ge (abs_le.mp h.1).2)
      · intro h
        contradiction
  | bridge b =>
    obtain ⟨hz,hm,hf⟩ := hp
    have h₁ : |S' b| ≤ 3*d := by simpa [hz] using hs b
    have h₂ (j) : |W' b j| ≤ 32*d := by simpa [hm] using hw b j
    cases q with
    | cycle o =>
      constructor
      · exact fun h => False.elim ((h.1 b).not_ge (abs_le.mp h₁).2)
      · intro h
        contradiction
    | bridge s =>
      constructor
      · intro h
        by_cases hsb : s = b
        · exact congrArg Profile.bridge hsb
        rcases hf s hsb with he|⟨j,hj⟩
        · exfalso
          linarith [abs_le.mp h.1, abs_le.mp (hs s)]
        · exfalso
          linarith [abs_sub_abs_le_abs_sub (W s j) (W' s j), h.2 j, hw s j]
      · rintro h
        cases h
        exact ⟨h₁,h₂⟩


/-- `lem:estimation` -/
theorem reliable_width {J : Type} (R : Scan J) (P E : Entry → ℝ) (p : Profile)
    (τ gap η : ℝ) (ht : 0 < τ) (hg : 0 < gap) (hg' : gap < 1)
    (he : 0 < η) (hs : 18*η ≤ τ*gap) (hv : τ-η ≤ width E)
    (hm : Margin gap p (singleScore R P) (mixedScore R P))
    (herr : ∀ e, |P e - E e| ≤ η) (q : Profile) : Predicts R η E q ↔ q = p := by
  have hτ := mul_le_of_le_one_right ht.le hg'.le
  have hwidth : 2*η < width E := by linarith
  have hden : 0 < width E - η := by linarith
  have hd : 16*(η/(width E - η)) < gap := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_right hv hg.le, mul_pos he (sub_pos.mpr hg')]
  have hl := empirical_log_bound P E η he hwidth herr
  refine (and_iff_right hwidth).trans (margin_identifies gap _ (by positivity) hd _ _ _ _ ?_ ?_ p hm q)
  · intro s
    unfold singleScore
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (hl (R.same s 0)), abs_le.mp (hl (R.same s 1)),
      abs_le.mp (hl (R.same s 2))]
  · intro s j
    apply mixed_error
    exact fun u v r => hl (R.probe s j u v r)

/-- `thm:global` -/
theorem correct_prefix {I J N : Type} [Fintype I] (R : Scan J)
    (P E : I → Entry → ℝ) (p : I → Profile) (target : N) (reps : Set I) (hr : reps.Nonempty)
    (decodes : Set I → (I → Profile) → N → Prop)
    (sound : ∀ A label x, (∀ i ∈ A, label i = p i) → decodes A label x → x = target)
    (enough : ∀ A, reps ⊆ A → decodes A p target)
    (τ gap η : ℝ) (ht : 0 < τ) (hg : 0 < gap) (hg' : gap < 1)
    (he : 0 < η) (hs : 18*η ≤ τ*gap)
    (hw : ∀ i ∈ reps, τ ≤ width (P i))
    (hm : ∀ i, Margin gap (p i) (singleScore R (P i)) (mixedScore R (P i)))
    (herr : ∀ i e, |P i e - E i e| ≤ η) :
    (∃ v, FirstAt R η E decodes v target) ∧
    ∀ v x, FirstAt R η E decodes v x → x = target := by
  classical
  let f (i : I) := width (E i)
  have hrep (i : I) (hi : i ∈ reps) : τ-η ≤ f i := by
    apply le_inf'
    intro e _
    have hp : width (P i) ≤ P i e := inf'_le _ (mem_univ e)
    linarith [hw i hi, abs_le.mp (herr i e)]
  obtain ⟨i₀,hi₀,hmin⟩ := reps.toFinset.exists_min_image f (Set.toFinset_nonempty.mpr hr)
  have hwide := hrep i₀ (Set.mem_toFinset.mp hi₀)
  have hgood (i : I) (hi : f i₀ ≤ f i) (q : Profile) :
      Predicts R η (E i) q ↔ q = p i :=
    reliable_width R (P i) (E i) (p i) τ gap η ht hg hg' he hs (hwide.trans hi) (hm i) (herr i) q
  have hsnd (v : ℝ) (hv : f i₀ ≤ v) (x : N) (hx : CompleteAt R η E decodes v x) :
      x = target := by
    obtain ⟨label,hlabel,hdec⟩ := hx
    exact sound _ label x (fun i hi => (hgood i (hv.trans hi) _).mp (hlabel i hi).1) hdec
  have hc : CompleteAt R η E decodes (f i₀) target :=
    ⟨p,fun i hi => ⟨(hgood i hi _).mpr rfl,fun q => (hgood i hi q).mp⟩,
      enough _ (fun i hi => hmin i (Set.mem_toFinset.mpr hi))⟩
  constructor
  · let A := univ.filter fun i => ∃ x, CompleteAt R η E decodes (f i) x
    have h₀ : i₀ ∈ A := mem_filter.mpr ⟨mem_univ _,target,hc⟩
    obtain ⟨j,hj,hmax⟩ := A.exists_max_image f ⟨_,h₀⟩
    obtain ⟨x,hx⟩ := (mem_filter.mp hj).2
    have hxt := hsnd _ (hmax _ h₀) _ hx
    subst x
    refine ⟨f j,⟨j,rfl⟩,hx,?_⟩
    intro i hi y hy
    exact hi.not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,y,hy⟩))
  · rintro v x ⟨_,hx,hv⟩
    exact hsnd v (le_of_not_gt fun h => hv i₀ h _ hc) x hx

end FourCycleCalibration
