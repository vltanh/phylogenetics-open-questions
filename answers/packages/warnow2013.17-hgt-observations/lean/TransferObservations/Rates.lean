module
public import TransferObservations.Model

@[expose] public noncomputable section
namespace TransferObservations


/-- Theorem 3's analytic JC step, from mismatch-frequency accuracy
to the uniform distance radius. -/
theorem jcClose (p ph z ξ : ℝ)
    (positive : 0 < ξ) (fid : 0 < z) (low : z ≤ 1 - (4/3) * p)
    (err : |ph - p| ≤ z * min 1 ξ / 4) :
    0 < 1 - (4/3) * ph ∧ |jcDistance ph - jcDistance p| < ξ := by
  let v := 1 - (4/3)*p
  let u := 1 - (4/3)*ph
  have hv : z ≤ v := low
  have hv' := fid.trans_le hv
  have e := abs_le.mp err
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left 1 ξ) fid.le
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right 1 ξ) fid.le
  have hu : z/2 ≤ u := by unfold u v at *; linarith
  have hu' : 0 < u := by linarith
  have difference : u - v ≤ z * ξ / 3 ∧ v - u ≤ z * ξ / 3 := by
    unfold u v; constructor <;> linarith
  refine ⟨hu',?_⟩
  have bound (x y : ℝ) (hx : 0 < x) (hy : z/2 ≤ y) (gap : x-y ≤ z*ξ /3) :
      Real.log x - Real.log y < ξ := by
    have pos : 0 < y := by linarith
    rw [← Real.log_div hx.ne' pos.ne']
    apply lt_of_le_of_lt (Real.log_le_sub_one_of_pos (div_pos hx pos))
    rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
    nlinarith [mul_pos fid positive]
  have a := bound u v hu' (by linarith) difference.1
  have b := bound v u hv' hu difference.2
  change |-(3/4)*Real.log u - -(3/4)*Real.log v| < ξ
  rw [abs_lt]
  constructor <;> linarith


/-- Theorem 4, characterize the probability region after choosing
an unknown distribution of transfer groups. -/
theorem attainable (q : ℝ) (i : Quartet) (p : Quartet → ℝ)
    (positive : 0 < q) (small : q < 1) :
    (∃ g : Quartet → ℝ, ProbVec g ∧ quartetMix q i g = p) ↔
      ProbVec p ∧ q ≤ p i := by
  have delta : 0 < 1-q := by linarith
  constructor
  · rintro ⟨g,⟨h,s⟩,rfl⟩
    unfold ProbVec quartetMix
    refine ⟨⟨fun j => add_nonneg ?_ (mul_nonneg delta.le (h j)),?_⟩,?_⟩
    · split <;> linarith
    · simp [Finset.sum_add_distrib,← Finset.mul_sum,s]
    simp [mul_nonneg delta.le (h i)]
  rintro ⟨⟨h,s⟩,hi⟩
  let g := fun j => (p j - if j = i then q else 0)/(1-q)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro j
    apply div_nonneg _ delta.le
    split
    · subst j; linarith
    exact sub_nonneg.mpr (h j)
  · simp [g,← Finset.sum_div,Finset.sum_sub_distrib,s,delta.ne']
  funext j
  simp only [quartetMix,g,mul_div_cancel₀ _ delta.ne']
  ring


/-- Theorem 4, exact two- and three-way collisions in the observable law. -/
theorem thresholds (q : ℝ) (_positive : 0 < q) (_small : q < 1) :
    ((∃ (p : Quartet → ℝ) (i j : Quartet), i ≠ j ∧ ProbVec p ∧
        q ≤ p i ∧ q ≤ p j) ↔ q ≤ 1/2) ∧
    ((∃ p : Quartet → ℝ, ProbVec p ∧ ∀ i, q ≤ p i) ↔ q ≤ 1/3) := by
  have pair (p : Quartet → ℝ) (hp : ProbVec p) (i j : Quartet) (ne : i ≠ j) :
      p i + p j ≤ 1 := by
    have s := Finset.sum_le_sum_of_subset_of_nonneg (f:=p)
      (Finset.subset_univ ({i,j}:Finset Quartet)) (by intros k _ _; exact hp.1 k)
    simpa [ne,hp.2] using s
  constructor
  · constructor
    · rintro ⟨p,i,j,ne,hp,hi,hj⟩
      linarith [pair p hp i j ne]
    intro b
    refine ⟨fun k => if k = 2 then 0 else 1/2,0,1,by decide,⟨?_,?_⟩,?_,?_⟩
    · intro k; dsimp; split <;> norm_num
    · norm_num [Quartet,Fin.sum_univ_succ]
    · simpa using b
    simpa using b
  constructor
  · rintro ⟨p,hp,hq⟩
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hq j)
    simp [hp.2,Quartet] at ht
    linarith
  intro b
  refine ⟨fun _ => 1/3,⟨fun _ => by norm_num,?_⟩,fun _ => b⟩
  norm_num [Quartet,Fin.sum_univ_succ]

end TransferObservations
