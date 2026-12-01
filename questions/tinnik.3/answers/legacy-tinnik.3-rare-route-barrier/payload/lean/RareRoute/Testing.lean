import RareRoute.Trees
import RareRoute.Routing

namespace RareRoute
open Finset
noncomputable section

/-- A randomized decision procedure returns the first network with this
conditional probability. The channel may include arbitrary further data. -/
def decisionRisk {D : Type*} (r m : ℕ) (left right : Fin (r+1) → D)
    (test : (Fin m → D) → ℝ) : ℝ :=
  (∑ w : Fin m → Fin (r+1), productMass (sourceMass r) w *
    ((1-test (fun j => left (w j))) + test (fun j => right (w j)))) / 2

theorem common_component_bound {D : Type*} (r m : ℕ)
    (left right : Fin (r+1) → D)
    (same : ∀ i, i ≠ 0 → left i = right i)
    (test : (Fin m → D) → ℝ) (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1) :
    (1-epsilon r)^m/2 ≤ decisionRisk r m left right test := by
  classical
  have point (w : Fin m → Fin (r+1)) :
      productMass (commonMass r) w ≤ productMass (sourceMass r) w *
        ((1-test (fun j => left (w j))) + test (fun j => right (w j))) := by
    by_cases h : ∀ j, w j ≠ 0
    · have he : (fun j => left (w j)) = (fun j => right (w j)) := by
        funext j
        exact same (w j) (h j)
      rw [product_common_eq r m w h, he]
      have ht : (1-test (fun j => right (w j))) + test (fun j => right (w j)) = 1 := by ring
      rw [ht,mul_one]
    · push_neg at h
      rw [product_common_zero r m w h]
      apply mul_nonneg
      · exact prod_nonneg (fun j _ => sourceMass_nonneg r (w j))
      · linarith [(range (fun j => left (w j))).2,
          (range (fun j => right (w j))).1]
  have hsum := sum_le_sum (fun w _ => point w)
  rw [common_product_total] at hsum
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2 hsum

def networkRisk (k m : ℕ) (test : (Fin m → MTree.Display) → ℝ) : ℝ :=
  decisionRisk (k+1) m
    (fun i => MTree.emitted false k i.val)
    (fun i => MTree.emitted true k i.val) test

/-- Actual ladder emissions instantiate the general testing inequality. -/
theorem ladder_testing_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1) :
    (1-epsilon (k+1))^m/2 ≤ networkRisk k m test := by
  apply common_component_bound
  · intro i hi
    exact MTree.emitted_common k i.val (by
      intro h
      apply hi
      exact Fin.ext h)
  · exact range

/-- The optimum decoder for direct displayed-tree observations: a unique
special cherry decides; if neither occurred, use a fair tie break. -/
def displayedTest {m : ℕ} (data : Fin m → MTree.Display) : ℝ :=
  if ∃ j, ({0,3} : Finset ℕ) ∈ MTree.displayCherries (data j) then 1
  else if ∃ j, ({1,3} : Finset ℕ) ∈ MTree.displayCherries (data j) then 0
  else 1/2

theorem displayedTest_range {m : ℕ} (data : Fin m → MTree.Display) :
    0 ≤ displayedTest data ∧ displayedTest data ≤ 1 := by
  unfold displayedTest
  split_ifs <;> norm_num

theorem displayedTest_left (k m : ℕ) (w : Fin m → Fin (k+2)) :
    displayedTest (fun j => MTree.emitted false k (w j).val) =
      if ∃ j, w j = 0 then 1 else 1/2 := by
  have hz : (∃ j, (w j).val = 0) ↔ ∃ j, w j = 0 := by
    constructor
    · rintro ⟨j,hj⟩; exact ⟨j,Fin.ext hj⟩
    · rintro ⟨j,hj⟩; exact ⟨j,by simp [hj]⟩
  simp [displayedTest, MTree.emitted_ax, MTree.emitted_bx, hz]

theorem displayedTest_right (k m : ℕ) (w : Fin m → Fin (k+2)) :
    displayedTest (fun j => MTree.emitted true k (w j).val) =
      if ∃ j, w j = 0 then 0 else 1/2 := by
  have hz : (∃ j, (w j).val = 0) ↔ ∃ j, w j = 0 := by
    constructor
    · rintro ⟨j,hj⟩; exact ⟨j,Fin.ext hj⟩
    · rintro ⟨j,hj⟩; exact ⟨j,by simp [hj]⟩
  simp [displayedTest, MTree.emitted_ax, MTree.emitted_bx, hz]

theorem displayed_exact_risk (k m : ℕ) :
    networkRisk k m displayedTest = (1-epsilon (k+1))^m/2 := by
  unfold networkRisk decisionRisk
  have point (w : Fin m → Fin (k+2)) :
      productMass (sourceMass (k+1)) w *
        ((1-displayedTest (fun j => MTree.emitted false k (w j).val)) +
          displayedTest (fun j => MTree.emitted true k (w j).val)) =
      productMass (commonMass (k+1)) w := by
    rw [displayedTest_left, displayedTest_right]
    by_cases h : ∃ j, w j = 0
    · simp [h,product_common_zero (k+1) m w h]
    · have hn : ∀ j, w j ≠ 0 := by simpa using h
      rw [product_common_eq (k+1) m w hn]
      simp [h]
  simp only [point, common_product_total]

theorem bernoulli_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1-(m:ℝ)*x ≤ (1-x)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hprod := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      rw [pow_succ]
      have hextra : 0 ≤ (m:ℝ)*x^2 := by positivity
      push_cast
      nlinarith

theorem loci_lower_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1)
    (accuracy : networkRisk k m test ≤ 1/4) :
    (2:ℝ)^k ≤ m := by
  have hb := ladder_testing_bound k m test range
  have he := bernoulli_lower (epsilon (k+1)) (epsilon_pos _).le (epsilon_le_one _) m
  have hp : 0 < (2:ℝ)^(k+1) := by positivity
  have h : 1/2 ≤ (m:ℝ)*epsilon (k+1) := by linarith
  rw [epsilon] at h
  have hm := (le_div_iff₀ hp).1 (show 1/2 ≤ (m:ℝ)/(2:ℝ)^(k+1) by
    simpa [div_eq_mul_inv] using h)
  rw [pow_succ] at hm
  nlinarith

end
end RareRoute
