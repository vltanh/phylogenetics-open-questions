module
public import StairsTwo.Defs
public noncomputable section
namespace StairsTwo
open Filter Topology

theorem finiteFirst (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (Tree.raw w) = G M w n / tcoeff M n := by
  sorry

theorem finiteSecond (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (fun t => (t.raw w)^2) = H M w n / tcoeff M n := by
  sorry

theorem triangleIdentity {r : ℕ} (a b : Fin r → Coeff) (X Y : Coeff) (n : ℕ) : bilinear (factors a b) X Y n = ∑ k, triangle (a k) (b k) X Y n := by
  sorry

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = (G M ratio n / tcoeff M n)/(n-1 : ℕ) ∧ variance M n = (H M ratio n / tcoeff M n-(G M ratio n / tcoeff M n)^2)/((n-1 : ℕ) : ℝ)^2 := by
  sorry

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (49/1620 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .yule n ∧ (49/2880 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .uniform n := by
  sorry

theorem asymptoticMean (M : Model) : Tendsto (fun n : ℕ => Real.sqrt n*(mean M n-alpha M)) atTop (𝓝 0) := by
  sorry

theorem gaussian (M : Model) : ∃ v : ℝ, (match M with | .yule => (49/1620 : ℝ) | .uniform => 49/2880) ≤ v ∧ Tendsto (fun n : ℕ => (n : ℝ)*variance M n) atTop (𝓝 v) ∧ ∀ x : ℝ, Tendsto (fun n => dist M n x) atTop (𝓝 (normalCDF (x/Real.sqrt v))) := by
  sorry

theorem centerOrder : alpha .uniform < 1/2 ∧ (1/2 : ℝ) < alpha .yule := by
  sorry

theorem risk (M : Model) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n := by
  sorry

end StairsTwo
