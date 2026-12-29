module
public import SideSTAR.Defs
public section

namespace SideSTARChallenge
open SideSTAR Finset
open scoped Classical
theorem moment (p x : ℝ) (m : ℕ) :
    expect p (fun k => x^k) m = (p*x+1-p)^m := by
  sorry

theorem survival (p : ℝ) (m : ℕ) :
    expect p usual m = 1-(1-p)^m := by
  sorry

theorem correction (p c : ℝ) (hp : 0 < p) (m : ℕ) (hm : m ≠ 0) :
    expect p (fun k => c * fixWeight p k) m = c := by
  sorry

theorem variance (p : ℝ) (hp : 0 < p) (m : ℕ) :
    expect p (fun k => (fixWeight p k - 1)^2) m = ((1-p)/p)^m := by
  sorry

theorem uniqueWeights (p c : ℝ) (hp : 0 < p) (w : ℕ → ℝ) (w0 : w 0 = 0)
    (flat : ∀ m, m ≠ 0 → expect p w m = c) :
    w = fun k => c * fixWeight p k := by
  sorry

theorem weightSign (p : ℝ) (hp : 0 < p) (_hi : p ≤ 1) :
    (∀ k, 0 ≤ fixWeight p k) ↔ 1/2 ≤ p := by
  sorry

theorem scoreDiff (j : ℕ) (a o h b : ℝ) (u v : Fin j → ℝ) :
    q (j+3) o b (h+o+∑ i, v i) - q (j+3) a b (h+a+∑ i, u i) =
      ∑ i, (o-a+u i-v i) := by
  sorry

theorem opposite (a b c d e f : ℝ) :
    q 4 a (a+b+c) (a+d+e) = q 4 f (f+b+d) (f+c+e) := by
  sorry

theorem signSum (j : ℕ) (hj : 0 < j) (g : Fin j → ℝ) (pos : ∀ i, 0 < g i) :
    0 < ∑ i, g i := by
  sorry

theorem avgPos (x y t : ℝ) (px : 0 < x) (py : 0 < y)
    (pt : 0 ≤ t) (qt : t ≤ 1) : 0 < mean x y t := by
  sorry

theorem reduction (a o u v x y d : ℝ) :
    o-a+join u x d-join v y d = mean (o-a+u-v) (o-a+x-y) (1/2) := by
  sorry

theorem averages (a u v x y t : ℝ) :
    mean u x t - a = mean (u-a) (x-a) t ∧
    mean v y t - mean u x t = mean (v-u) (y-x) t := by
  sorry

theorem tripleMeans (x y : ℝ) :
    ((x+y)+x+x)/3 = ab x y ∧ ((x+x)+x+x)/3 = ac x := by
  sorry

theorem high (x y a o u v e : ℝ) (px : 0 < x) (h : 12*e < y-x)
    (ha : |a+ab x y| ≤ e) (ho : |o| ≤ e)
    (hu : |u+ac x| ≤ e) (hv : |v| ≤ e) :
    0 < o-a+u-v ∧ a < o ∧ a < u := by
  sorry

theorem low (x y a o u v e : ℝ) (px : 3*e < 2*x) (h : 12*e < x-y)
    (ha : |a+ab x y| ≤ e) (ho : |o| ≤ e)
    (hu : |u+ac x| ≤ e) (hv : |v| ≤ e) :
    o-a+u-v < 0 ∧ u < a ∧ u < v := by
  sorry

theorem interval (x y : ℝ) (px : 0 < x) (ne : y ≠ x) :
    ∃ e : ℝ, 0 < e ∧ (12*e < y-x ∨ (3*e < 2*x ∧ 12*e < x-y)) := by
  sorry

theorem alternatives (p : ℝ) (hp : 0 < p) (w : ℕ → ℝ) (zero : w 0 = 0)
    (one : 0 < w 1) : (∃ c : ℝ, 0 < c ∧ w = fun k => c * fixWeight p k) ∨
    (∃ m : ℕ, 2 ≤ m ∧ ∃ e : ℝ, 0 < e ∧
      (12*e < expect p w m - expect p w 1 ∨
       (3*e < 2 * expect p w 1 ∧ 12*e < expect p w 1 - expect p w m))) := by
  sorry

theorem standardGap (p : ℝ) (hp : 0 < p) (hi : p < 1) :
    expect p usual 1 = p ∧
    ab (expect p usual 1) (expect p usual 2) - ac (expect p usual 1) = gap p ∧
    0 < gap p ∧ gap p < 1 := by
  sorry

theorem longEdge (δ : ℝ) (pos : 0 < δ) (small : δ < 1) :
    0 < long δ ∧ Real.exp (-(long δ)) + δ/10000 +
    Real.exp (-3*long δ/2) + Real.exp (-(long δ)/2) ≤ 4*(δ/10000) := by
  sorry

theorem five (p a o u v : ℝ) (hp : 0 < p) (hi : p < 1)
    (ha : |a+ab (expect p usual 1) (expect p usual 2)| ≤ 12*(gap p/10000))
    (ho : |o| ≤ 12*(gap p/10000)) (hu : |u+ac (expect p usual 1)| ≤ 12*(gap p/10000))
    (hv : |v| ≤ 12*(gap p/10000)) :
    0 < o-a+u-v ∧ a < o ∧ a < u := by
  sorry

theorem quartet (p D E r s t u : ℝ) (hp : 0 < p) (hi : p < 1) (de : E < D)
    (rt : t ≤ r) (su : u ≤ s) : four p E t u < four p D r s := by
  sorry

theorem caterpillar (s t : ℝ) (hs : 0 < s) :
    let T := fun r : ℝ => 1 - 2 * Real.exp (-r) / 3
    let U := fun r : ℝ => Real.exp (-r) / 3
    T s + T (s+t) + U t + U t - (U s + U (s+t) + T t + U t) =
      (1 - Real.exp (-s)) * (1 + Real.exp (-t)) ∧
    U s + U (s+t) + T t + U t < T s + T (s+t) + U t + U t := by
  sorry

theorem split (p A B C D r s t u v w x y : ℝ) (hp : 0 < p) (hi : p < 1)
    (de : C+D < A+B) (h : v+w+x+y ≤ r+s+t+u) :
    four p C v w + four p D x y < four p A r s + four p B t u := by
  sorry

theorem exchange :
    ((1:ℝ)/6)*(1+2/3) + (5/6)*(1/3) = 5/9 ∧
    cross (3/4) (3/4) = -7/16 ∧ cross (3/4) (1/2) = -3/8 ∧
    cross (1/2) (1/2) = -11/36 ∧
    -(5/16*1+7/16*(1+2/3)+3/16*(1+2/3+1/2)) = (-139:ℝ)/96 := by
  sorry

theorem doubletons :
    let a : ℝ := -7/16
    let b : ℝ := -3/8
    let c : ℝ := -11/36
    let d : ℝ := -139/96
    let s := a+4*b
    let t := d+2*b+2*c
    let B := join b b d
    let C := join c c d
    let S := a+2*b+B
    let T := d+2*b+C
    let U := 2*B+2*C
    let H := a+2*B
    let J := 2*B+join C C d
    d < a ∧ a < b ∧ b < c ∧
    q 6 d t t = -25/144 ∧ q 6 a s s = 17/8 ∧
    17/8 < q 6 b s t ∧ 17/8 < q 6 c t t ∧
    q 5 d T T = -113/144 ∧ q 5 B S U = 101/288 ∧
    101/288 < q 5 a S S ∧ 101/288 < q 5 b S T ∧ 101/288 < q 5 C T U ∧
    q 4 B H J = -101/72 ∧ q 4 a H H - q 4 B H J = 1/144 := by
  sorry

theorem errorBudget :
    4*(2*Real.exp (-20)+2/10^8) < 1/10^6 ∧
    2*(3/2)^2*14*(1/(10:ℝ)^6) < 1/144 := by
  sorry

open MeasureTheory Filter ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory Function

theorem available {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (ix : Integrable (X 0) μ) (iy : Integrable (Y 0) μ)
    (dx : Pairwise ((· ⟂ᵢ[μ] ·) on X)) (dy : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (lx : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ly : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (pos : 0 < μ[Y 0]) :
    ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, 0 < sampleAvg (fun i => Y i ω) n) ∧
      Tendsto (fun n => sampleAvg (fun i => X i ω) n / sampleAvg (fun i => Y i ω) n)
        atTop (𝓝 (μ[X 0] / μ[Y 0])) := by
  sorry

theorem strictLimit (u v : ℕ → ℝ) (a b : ℝ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (lt : a < b) :
    ∀ᶠ n in atTop, u n < v n := by
  sorry

theorem falseTree (p : ℝ) (hp : 0 < p) (hi : p < 1) :
    let x := expect p usual 1
    let y := expect p usual 2
    let d := ((x+y)+(x+x+x)+(x+x+x))/3
    0 < ac x ∧ ac x < ab x y ∧ ab x y < d ∧ d < 2+3*p := by
  sorry

end SideSTARChallenge
