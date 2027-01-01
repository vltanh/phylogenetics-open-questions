module

public import CriticalCensus.Reach

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem blur_box {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hD : Cells b H M π θ C J) {n : ℕ} (hn : H ≤ n)
    {g : Vec d → ℝ} (hg : box g) (hm : Measurable g) : box (blur J n g) := by
  intro c
  obtain ⟨⟨hp,hi,he,_⟩,_⟩ := (hD n hn).1 c
  have hgi := hi.bdd_mul hm.aestronglyMeasurable (c := 1)
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg z).1]
      exact (hg z).2)
  constructor
  · exact integral_nonneg fun z => mul_nonneg (hg z).1 (hp z)
  · exact (integral_mono hgi hi fun z => mul_le_of_le_one_left (hp z) (hg z).2).trans_eq he

private theorem expectation_eq {q b n : ℕ} {M : Channel q} (hM : Stochastic M)
    (x : Level q) {u v : Level q → ℝ} (h : ∀ y, reachableList b M n x y → u y = v y) :
    forest b M n x u = forest b M n x v := by
  have hz : forest b M n x (fun y => |u y - v y|) ≤ 0 := by
    by_contra! hpos
    obtain ⟨y,hy,hlt⟩ := (positive_forest hM b n x _ (fun y => abs_nonneg (u y - v y))).mp hpos
    simp [h y hy] at hlt
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_trans ?_ hz
  rw [← forest_sub]
  apply abs_le.mpr
  constructor
  · rw [neg_le, ← neg_one_mul, ← forest_scale hM]
    apply forest_mono hM
    intro y _
    rw [neg_one_mul]
    exact neg_le_abs _
  · exact forest_mono hM b n x fun _ _ => le_abs_self _

theorem recover {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hM : Stochastic M) (hD : Cells b H M π θ C J)
    {n : ℕ} (hn : H ≤ n) {f : Counts (d+1) → ℝ} (hf : box f) :
    ∃ g, box g ∧ Measurable g ∧ ∀ i, law b M n i f = law b M n i (blur J n g) := by
  classical
  let A := fun y : Level (d+1) => ∃ i, reachableList b M n [i] y
  let t := fun (y : Level (d+1)) (z : Vec d) =>
    if A y ∧ 0 < J n (counts y) z then f (counts y) else 0
  let g := fun z => ⨆ y, t y z
  have ht (y : Level (d+1)) : box (t y) := by
    intro z
    unfold t
    split
    · exact hf _
    · exact ⟨le_rfl,zero_le_one⟩
  have hle (y : Level (d+1)) (z : Vec d) : t y z ≤ g z := by
    apply le_ciSup (f := fun x => t x z) _ y
    exact ⟨1, by rintro _ ⟨w,rfl⟩; exact (ht w z).2⟩
  refine ⟨g, fun z => ⟨(ht [] z).1.trans (hle [] z), ciSup_le fun y => (ht y z).2⟩, ?_, ?_⟩
  · apply Measurable.iSup
    intro y
    apply Measurable.ite _ measurable_const measurable_const
    by_cases ha : A y
    · simpa only [ha, true_and] using
        (measurableSet_lt (measurable_const (a := (0:ℝ))) (((hD n hn).1 (counts y)).2.1))
    · simp [ha]
  · intro i
    apply expectation_eq hM
    intro x hx
    change f (counts x) = ∫ z, g z * J n (counts x) z
    have he : ∀ z, g z * J n (counts x) z = f (counts x) * J n (counts x) z := by
      intro z
      have hx' : A x := ⟨i,hx⟩
      rcases (((hD n hn).1 (counts x)).1.1 z).eq_or_lt with hz|hz
      · simp [← hz]
      apply congrArg (· * J n (counts x) z)
      refine le_antisymm (ciSup_le ?_) ?_
      · intro y
        unfold t
        split
        · next h =>
          obtain ⟨⟨j,hy⟩,hp⟩ := h
          rw [(hD n hn).2 i j x y hx hy z hz hp]
        · exact (hf _).1
      · simpa [t,hx',hz] using hle x z
    simp_rw [he]
    rw [integral_const_mul, (((hD n hn).1 (counts x)).1.2.2.1), mul_one]

end CriticalCensus
