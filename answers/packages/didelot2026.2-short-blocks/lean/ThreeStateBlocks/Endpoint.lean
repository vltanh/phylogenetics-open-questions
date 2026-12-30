module

public import ThreeStateBlocks.Source

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {n : ℕ}

/-- `thm:letter` A grouped match run followed by a retained site equals the sitewise endpoint update. -/
theorem runKernel (P : Mat ℝ n) (p x : Vec ℝ n) (k : ℕ) (y : Bool) :
    (List.replicate k false ++ [y]).foldl (letterStep P p) x =
      (x ᵥ* runs P p k) ᵥ* Matrix.diagonal (letter p y) := by
  have e : (List.replicate k false).foldl (letterStep P p) x =
      x ᵥ* (P * Matrix.diagonal (letter p false)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, ih, pow_succ]
      simp [letterStep, Matrix.vecMul_vecMul]
  rw [List.foldl_append,e]
  simp [runs, letterStep, Matrix.vecMul_vecMul, Matrix.mul_assoc]

lemma stepFactor (P : Mat ℝ n) (p x : Vec ℝ n) (y : Bool) :
    letterStep P p x y ᵥ* P =
      wordFactor [y] • advance P p (x ᵥ* P) y := by
  unfold letterStep
  rw [← Matrix.vecMul_vecMul]
  funext i
  conv => lhs; rw [Matrix.vecMul_apply]; unfold dotProduct
  simp only [Matrix.vecMul_diagonal, Matrix.col, Pi.smul_apply, smul_eq_mul, advance, mul_sum]
  apply sum_congr rfl
  intro j _
  cases y <;> simp [letter, wordFactor, density]
  ring

lemma endpointFactor (P : Mat ℝ n) (p x : Vec ℝ n) (ys : List Bool) :
    ys.foldl (letterStep P p) x ᵥ* P =
      wordFactor ys • ys.foldl (advance P p) (x ᵥ* P) := by
  have scale (xs : List Bool) (u : Vec ℝ n) (r : ℝ) :
      xs.foldl (advance P p) (r • u) = r • xs.foldl (advance P p) u := by
    induction xs generalizing u with
    | nil => rfl
    | cons y xs ih =>
      have h : advance P p (r • u) y = r • advance P p u y := by
        funext i
        simp [advance, mul_sum, mul_assoc]
      rw [List.foldl_cons, List.foldl_cons, h, ih]
  induction ys generalizing x with
  | nil => simp [wordFactor]
  | cons y ys ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, stepFactor, scale, smul_smul]
    have h : wordFactor ys * wordFactor [y] = wordFactor (y::ys) := by
      cases y <;> simp [wordFactor, pow_succ]
    rw [h]

/-- `thm:letter` A fixed endpoint word contributes one third of the mismatch mass at each differing site. -/
theorem letterProbability (pi : Vec ℝ n) (P : Mat ℝ n) (p : Vec ℝ n)
    (hu : unitRows P) (hs : steady pi P) (ys : List Bool) :
    endpoint pi P p ys = wordFactor ys * prob pi P p ys := by
  have hp : pi ᵥ* P = pi := funext hs
  have endStep (x : Vec ℝ n) : (∑ i, (x ᵥ* P) i) = ∑ i, x i := by
    unfold unitRows at hu
    simp only [Matrix.vecMul, dotProduct]
    rw [sum_comm]
    simp only [← mul_sum, hu, mul_one]
  unfold endpoint prob
  rw [← endStep, endpointFactor, hp]
  simp [mul_sum]

/-- `thm:letter` Equal import rates give exact equality of the stationary endpoint likelihoods. -/
theorem nestedSource (a b w p₀ pI : ℝ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1)
    (ys : List Bool) :
    endpoint (start a b w) (fork a b w) ![p₀,pI,pI] ys =
      endpoint (startTwo a b) (binary a b) ![p₀,pI] ys := by
  have hu : unitRows (binary a b) := by
    intro i
    fin_cases i <;> simp [binary, Fin.sum_univ_two]
  have hs : steady (startTwo a b) (binary a b) := by
    intro j
    fin_cases j <;> simp [startTwo, binary, Fin.sum_univ_two] <;> ring
  have hf := stationaryFork a b w ha hb hw
  rw [letterProbability _ _ _ hf.1.2 hf.2.1.2.2, letterProbability _ _ _ hu hs, equalEmissions]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `thm:letter` The endpoint factor cancels in ratios of finite prior averages of a fixed word likelihood. -/
theorem priorRatio (w : ι → ℝ) (v : κ → ℝ)
    (pi : ι → Vec ℝ 3) (P : ι → Mat ℝ 3) (p : ι → Vec ℝ 3)
    (rho : κ → Vec ℝ 2) (Q : κ → Mat ℝ 2) (q : κ → Vec ℝ 2)
    (h : ∀ i, unitRows (P i) ∧ steady (pi i) (P i))
    (g : ∀ j, unitRows (Q j) ∧ steady (rho j) (Q j)) (ys : List Bool)
    (hn : priorMean v (fun j => prob (rho j) (Q j) (q j) ys) ≠ 0) :
    priorMean v (fun j => endpoint (rho j) (Q j) (q j) ys) ≠ 0 ∧
    priorMean w (fun i => endpoint (pi i) (P i) (p i) ys) /
      priorMean v (fun j => endpoint (rho j) (Q j) (q j) ys) =
    priorMean w (fun i => prob (pi i) (P i) (p i) ys) /
      priorMean v (fun j => prob (rho j) (Q j) (q j) ys) := by
  have he (i) := letterProbability _ _ (p i) (h i).1 (h i).2 ys
  have hf (j) := letterProbability _ _ (q j) (g j).1 (g j).2 ys
  have hw : wordFactor ys ≠ 0 := by unfold wordFactor; positivity
  simp only [priorMean, he, hf, mul_left_comm _ (wordFactor ys), ← mul_sum] at hn ⊢
  exact ⟨mul_ne_zero hw hn, mul_div_mul_left _ _ hw⟩

end ThreeStateBlocks
