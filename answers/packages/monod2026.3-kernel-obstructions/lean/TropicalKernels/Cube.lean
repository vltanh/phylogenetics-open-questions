import TropicalKernels.Geometry

namespace TropicalKernels
open scoped BigOperators
noncomputable section

/-- Paired half-coordinates turn the supremum distance into oscillation distance. -/
def cubeCoordinates (x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![x 0 / ((2 : ℕ) : ℝ), -x 0 / ((2 : ℕ) : ℝ), x 1 / ((2 : ℕ) : ℝ), -x 1 / ((2 : ℕ) : ℝ), x 2 / ((2 : ℕ) : ℝ), -x 2 / ((2 : ℕ) : ℝ)]

def cubeDistance (x y : Fin 3 → ℝ) : ℝ :=
  max |x 0 - y 0| (max |x 1 - y 1| |x 2 - y 2|)

def cubeIndex {q : ℕ} (k : Fin q) : Fin 6 :=
  if hk : k.val < 6 then ⟨k.val, hk⟩ else ⟨0, Nat.zero_lt_succ 5⟩

def cubeHeights {q : ℕ} (x : Fin 3 → ℝ) (R : ℝ) (k : Fin q) : ℝ :=
  (R + 1) * ((k.val : ℝ) + 1) + R + cubeCoordinates x (cubeIndex k)

def cubeRadius {α : Type*} [Fintype α] (x : α → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ k, |x i k|

theorem cube_certificate (x y : Fin 3 → ℝ) :
    SpanCertificate (cubeCoordinates x) (cubeCoordinates y) (cubeDistance x y) := by
  have h0 : |x 0 - y 0| ≤ cubeDistance x y := le_max_left _ _
  have h1 : |x 1 - y 1| ≤ cubeDistance x y :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : |x 2 - y 2| ≤ cubeDistance x y :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hb0 := abs_le.mp h0
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  refine ⟨(abs_nonneg _).trans h0, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cubeCoordinates] <;> linarith
  · have attain : ∀ k : Fin 3, |x k - y k| = cubeDistance x y →
        ∃ i j : Fin 6,
          (cubeCoordinates x i - cubeCoordinates y i) -
            (cubeCoordinates x j - cubeCoordinates y j) = cubeDistance x y := by
      intro k hk
      by_cases hs : 0 ≤ x k - y k
      · rw [abs_of_nonneg hs] at hk
        fin_cases k
        · refine ⟨0, 1, ?_⟩
          change (x 0 - y 0) = cubeDistance x y at hk
          norm_num [cubeCoordinates]
          linarith
        · refine ⟨2, 3, ?_⟩
          change (x 1 - y 1) = cubeDistance x y at hk
          norm_num [cubeCoordinates]
          linarith
        · refine ⟨4, 5, ?_⟩
          change (x 2 - y 2) = cubeDistance x y at hk
          norm_num [cubeCoordinates]
          linarith
      · rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hs))] at hk
        fin_cases k
        · refine ⟨1, 0, ?_⟩
          change -(x 0 - y 0) = cubeDistance x y at hk
          norm_num [cubeCoordinates]
          linarith
        · refine ⟨3, 2, ?_⟩
          change -(x 1 - y 1) = cubeDistance x y at hk
          norm_num [cubeCoordinates]
          linarith
        · refine ⟨5, 4, ?_⟩
          change -(x 2 - y 2) = cubeDistance x y at hk
          norm_num [cubeCoordinates]
          linarith
    by_cases h : |x 0 - y 0| ≤ max |x 1 - y 1| |x 2 - y 2|
    · by_cases h12 : |x 1 - y 1| ≤ |x 2 - y 2|
      · apply attain 2
        rw [cubeDistance, max_eq_right h, max_eq_right h12]
      · apply attain 1
        rw [cubeDistance, max_eq_right h, max_eq_left (le_of_lt (lt_of_not_ge h12))]
    · apply attain 0
      rw [cubeDistance, max_eq_left (le_of_lt (lt_of_not_ge h))]

theorem cube_index_surjective (q : ℕ) (hq : 6 ≤ q) :
    Function.Surjective (@cubeIndex q) := by
  intro k
  refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hq⟩, ?_⟩
  simp [cubeIndex, k.isLt]

theorem cube_coordinate_bounds (x : Fin 3 → ℝ) (R : ℝ)
    (hR : ∀ k, |x k| ≤ R) (j : Fin 6) :
    -R / 2 ≤ cubeCoordinates x j ∧ cubeCoordinates x j ≤ R / 2 := by
  have h0 := abs_le.mp (hR 0)
  have h1 := abs_le.mp (hR 1)
  have h2 := abs_le.mp (hR 2)
  fin_cases j <;> norm_num [cubeCoordinates] <;> constructor <;> linarith

theorem cube_heights_strict {q : ℕ} (x : Fin 3 → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ k, |x k| ≤ R) :
    StrictHeights (@cubeHeights q x R) := by
  constructor
  · intro k
    have hk := cube_coordinate_bounds x R hb (cubeIndex k)
    have hn : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hm : 0 ≤ (R + 1) * (k.val : ℝ) :=
      mul_nonneg (by linarith) hn
    unfold cubeHeights
    nlinarith
  · intro k l hkl
    have hnat : k.val + 1 ≤ l.val := Nat.succ_le_of_lt hkl
    have hrank : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hnat
    have hbase := mul_le_mul_of_nonneg_left hrank (show 0 ≤ R + 1 by linarith)
    have hk := cube_coordinate_bounds x R hb (cubeIndex k)
    have hl := cube_coordinate_bounds x R hb (cubeIndex l)
    unfold cubeHeights
    nlinarith

theorem cube_heights_distance (q : ℕ) (hq : 6 ≤ q)
    (x y : Fin 3 → ℝ) (R : ℝ) :
    tropicalDist (@cubeHeights q x R) (@cubeHeights q y R) = cubeDistance x y := by
  have heq (z : Fin 3 → ℝ) : @cubeHeights q z R =
      fun k => (cubeCoordinates z ∘ cubeIndex) k +
        ((R + 1) * ((k.val : ℝ) + 1) + R) := by
    funext k
    simp only [cubeHeights, Function.comp_def]
    ring
  rw [heq x, heq y, tropicalDist_common_offset]
  rw [tropicalDist_reindex cubeIndex (cube_index_surjective q hq)]
  exact tropicalDist_eq_of_certificate _ _ _ (cube_certificate x y)

theorem cube_radius_bounds {α : Type*} [Fintype α] (x : α → Fin 3 → ℝ) :
    0 ≤ cubeRadius x ∧ ∀ i k, |x i k| ≤ cubeRadius x := by
  classical
  have hrow : ∀ i, 0 ≤ ∑ k, |x i k| := fun i =>
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  refine ⟨Finset.sum_nonneg (fun i _ => hrow i), ?_⟩
  intro i k
  exact (Finset.single_le_sum (fun j _ => abs_nonneg (x i j))
    (Finset.mem_univ k)).trans
    (Finset.single_le_sum (fun j _ => hrow j) (Finset.mem_univ i))

/-- Every finite configuration in the three-dimensional supremum norm is realized
isometrically inside one strict caterpillar topology on each fixed `q+1 ≥ 7` taxa. -/
theorem finite_cube_caterpillar_embedding {α : Type*} [Fintype α]
    (x : α → Fin 3 → ℝ) (q : ℕ) (hq : 6 ≤ q) :
    (∀ i, StrictUltrametric (caterpillar (@cubeHeights q (x i) (cubeRadius x)))) ∧
    ∀ i j, tropicalDist (caterpillar (@cubeHeights q (x i) (cubeRadius x)))
      (caterpillar (@cubeHeights q (x j) (cubeRadius x))) = cubeDistance (x i) (x j) := by
  have hr := cube_radius_bounds x
  refine ⟨fun i => caterpillar_strict _ (cube_heights_strict (x i) _ hr.1 (hr.2 i)), ?_⟩
  intro i j
  rw [caterpillar_distance]
  exact cube_heights_distance q hq (x i) (x j) _

end
end TropicalKernels
