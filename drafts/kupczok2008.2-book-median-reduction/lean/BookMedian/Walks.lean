import BookMedian.GlobalDefs

noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]
variable {bad : E → E → Prop}

theorem eNorm_nonneg (x : Vec E) : 0 ≤ eNorm x := Real.sqrt_nonneg _

theorem eNorm_sq (x : Vec E) : eNorm x ^ 2 = ∑ e, (x e) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem walk_length_nonneg {n : ℕ} (p : Walk bad n) : 0 ≤ p.length :=
  Finset.sum_nonneg fun _ _ => eNorm_nonneg _

theorem pathLengths_bddBelow (x y : Vec E) : BddBelow (pathLengths bad x y) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, p, _, _, rfl⟩
  exact walk_length_nonneg p

theorem intrinsic_le_walk {n : ℕ} (p : Walk bad n) :
    intrinsic bad p.start p.finish ≤ p.length :=
  csInf_le (pathLengths_bddBelow _ _) ⟨n, p, rfl, rfl, rfl⟩

theorem zero_admissible : Admissible bad (0 : Vec E) := by
  exact ⟨fun _ => le_rfl, fun _ _ _ => Or.inl rfl⟩

def coneWalk (x y : Vec E) (hx : Admissible bad x) (hy : Admissible bad y) :
    Walk bad 2 where
  vertex := ![x, 0, y]
  nonneg := by
    intro t e
    fin_cases t
    · exact hx.1 e
    · exact le_rfl
    · exact hy.1 e
  compatible := by
    intro t e f hef
    fin_cases t
    · rcases hx.2 e f hef with he | hf
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr ⟨hf, rfl⟩
    · rcases hy.2 e f hef with he | hf
      · exact Or.inl ⟨rfl, he⟩
      · exact Or.inr ⟨rfl, hf⟩

theorem pathLengths_nonempty {x y : Vec E}
    (hx : Admissible bad x) (hy : Admissible bad y) :
    (pathLengths bad x y).Nonempty := by
  refine ⟨(coneWalk x y hx hy).length, 2, coneWalk x y hx hy, ?_, ?_, rfl⟩
  · rfl
  · rfl

theorem intrinsic_nonneg {x y : Vec E}
    (hx : Admissible bad x) (hy : Admissible bad y) : 0 ≤ intrinsic bad x y := by
  apply le_csInf (pathLengths_nonempty hx hy)
  rintro r ⟨n, p, _, _, rfl⟩
  exact walk_length_nonneg p

theorem min_difference_sq_le (a b c : ℝ) :
    (min a c - min b c) ^ 2 ≤ (a - b) ^ 2 := by
  have hab : |min a c - min b c| ≤ |a - b| := by
    rcases le_total a c with ha | ha
    · rcases le_total b c with hb | hb
      · simp only [min_eq_left ha, min_eq_left hb]; exact le_rfl
      · rw [min_eq_left ha, min_eq_right hb,
          abs_of_nonpos (sub_nonpos.mpr ha),
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
        linarith
    · rcases le_total b c with hb | hb
      · rw [min_eq_right ha, min_eq_left hb,
          abs_of_nonneg (sub_nonneg.mpr hb),
          abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
        linarith
      · simp only [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
        exact abs_nonneg _
  have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hab
  simpa only [sq_abs] using h

theorem clip_segment_contraction (M x y : Vec E) :
    eNorm (clip M y - clip M x) ≤ eNorm (y - x) := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun e _ => min_difference_sq_le (y e) (x e) (M e)

theorem clip_admissible {M x : Vec E} (hM : ∀ e, 0 ≤ M e)
    (hx : Admissible bad x) : Admissible bad (clip M x) := by
  refine ⟨fun e => le_min (hx.1 e) (hM e), ?_⟩
  intro e f hef
  rcases hx.2 e f hef with he | hf
  · exact Or.inl (by simp [clip, he, min_eq_left (hM e)])
  · exact Or.inr (by simp [clip, hf, min_eq_left (hM f)])

theorem clip_inBox {M x : Vec E} (hM : ∀ e, 0 ≤ M e)
    (hx : ∀ e, 0 ≤ x e) : InBox M (clip M x) :=
  fun e => ⟨le_min (hx e) (hM e), min_le_right _ _⟩

theorem clip_fixed {M x : Vec E} (hx : InBox M x) : clip M x = x := by
  funext e
  exact min_eq_left (hx e).2

def clipWalk {n : ℕ} (M : Vec E) (hM : ∀ e, 0 ≤ M e) (p : Walk bad n) :
    Walk bad n where
  vertex := fun t => clip M (p.vertex t)
  nonneg := fun t e => le_min (p.nonneg t e) (hM e)
  compatible := by
    intro t e f hef
    rcases p.compatible t e f hef with he | hf
    · left
      simpa [clip, he.1, he.2, min_eq_left (hM e)]
    · right
      simpa [clip, hf.1, hf.2, min_eq_left (hM f)]

theorem clip_walk_length {n : ℕ} (M : Vec E) (hM : ∀ e, 0 ≤ M e)
    (p : Walk bad n) : (clipWalk M hM p).length ≤ p.length := by
  exact Finset.sum_le_sum fun t _ =>
    clip_segment_contraction M (p.vertex t.castSucc) (p.vertex t.succ)

/-- A contraction of the actual intrinsic path metric, with no geodesic
support, median, or projection optimality assumed. -/
theorem clip_intrinsic {M x y : Vec E} (hM : ∀ e, 0 ≤ M e)
    (hx : Admissible bad x) (hy : Admissible bad y) :
    intrinsic bad (clip M x) (clip M y) ≤ intrinsic bad x y := by
  apply le_csInf (pathLengths_nonempty hx hy)
  rintro r ⟨n, p, hp0, hp1, rfl⟩
  have h := intrinsic_le_walk (clipWalk M hM p)
  have h0 : (clipWalk M hM p).start = clip M x := by
    change clip M p.start = clip M x
    rw [hp0]
  have h1 : (clipWalk M hM p).finish = clip M y := by
    change clip M p.finish = clip M y
    rw [hp1]
  rw [h0, h1] at h
  exact h.trans (clip_walk_length M hM p)

theorem clip_loss {M x : Vec E} {data : I → Vec E} {weight : I → ℝ}
    (hM : ∀ e, 0 ≤ M e) (hx : Admissible bad x)
    (hd : ∀ i, Admissible bad (data i)) (hb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) :
    medianLoss bad data weight (clip M x) ≤ medianLoss bad data weight x := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have h := clip_intrinsic hM hx (hd i)
  simpa only [clip_fixed (hb i)] using h

theorem eNorm_box_bound {M x y : Vec E} (hx : InBox M x) (hy : InBox M y) :
    eNorm (y - x) ≤ legCap M := by
  have hs : ∑ e, (y e - x e) ^ 2 ≤ ∑ e, (M e) ^ 2 := by
    apply Finset.sum_le_sum
    intro e _
    have h1 : 0 ≤ M e - (y e - x e) := by linarith [(hx e).1, (hy e).2]
    have h2 : 0 ≤ M e + (y e - x e) := by linarith [(hy e).1, (hx e).2]
    nlinarith [mul_nonneg h1 h2]
  have hm : 0 ≤ ∑ e, (M e) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := eNorm_nonneg (y - x)
  have hsq := eNorm_sq (y - x)
  simp only [Pi.sub_apply] at hsq
  unfold legCap
  nlinarith [sq_nonneg (∑ e, (M e) ^ 2)]

/-- The Lorentz inequality is exactly a pair of polynomial inequalities. -/
theorem soc_squared_iff (x : Vec E) (r : ℝ) :
    eNorm x ≤ r ↔ 0 ≤ r ∧ (∑ e, (x e) ^ 2) ≤ r ^ 2 := by
  have hn := eNorm_nonneg x
  have hs := eNorm_sq x
  constructor
  · intro h
    exact ⟨hn.trans h, by nlinarith⟩
  · rintro ⟨hr, hsq⟩
    nlinarith

end BookMedian.Global
end
