module
public import GuideSP.Frames
public section

namespace GuideSPChallenge
open GuideSP Finset
open scoped Classical

variable {I A G : Type}

theorem spokes [Fintype I] (p : I → ℝ) (hp : Law p) (d C : I → I → ℝ) (c : I)
    (diag : ∀ i, C i i = 0) (via : ∀ i j, C i j ≤ d c i + d c j) :
    pairs p C ≤ star p d c := by
  sorry

theorem blend [Fintype I] (p : I → ℝ) (d : I → I → ℝ) (sym : ∀ i j, d i j = d j i) :
    avg p (fun i => (1+p i) * star p d i) =
      2 * (pairs p d - correction p d) := by
  sorry

theorem frequency [Fintype I] (p : I → ℝ) (hp : Law p) (d : I → I → ℝ)
    (sym : ∀ i j, d i j = d j i) (out : ℝ) (best : ∀ i, out ≤ star p d i) :
    (1+massSq p)*out ≤ 2*(pairs p d - correction p d) := by
  sorry

theorem original [Fintype I] (p : I → ℝ) (hp : Law p) (d : I → I → ℝ)
    (sym : ∀ i j, d i j = d j i) (nonneg : ∀ i j, 0 ≤ d i j)
    (out : ℝ) (best : ∀ i, out ≤ star p d i) :
    out ≤ (2-massSq p)*pairs p d := by
  sorry

theorem collision [Fintype I] [Fintype A] (p : I → ℝ) (hp : Law p) (x : I → A) (γ : ℝ)
    (size : (Fintype.card A:ℝ)*γ ≤ 1) (pos : 0 ≤ γ) :
    γ ≤ ∑ a, hist p x a ^ 2 := by
  sorry

theorem profileColumn [Fintype I] [Fintype A] (p : I → ℝ) (hp : Law p) (d : A → A → ℝ) (hd : Dist d)
    (x : I → A) (u v : A) (γ : ℝ)
    (size : (Fintype.card A:ℝ)*γ ≤ 1) (pos : 0 ≤ γ) :
    col p d x + γ*d u v ≤ reach p d x u + reach p d x v := by
  sorry

theorem profile [Fintype I] [Fintype A] {C : Type} [Fintype C] (p : I → ℝ) (hp : Law p) (d : A → A → ℝ)
    (hd : Dist d) (x : C → I → A) (u v : C → A) (γ : ℝ)
    (size : (Fintype.card A:ℝ)*γ ≤ 1) (pos : 0 ≤ γ) :
    (∑ c, col p d (x c)) + γ*(∑ c, d (u c) (v c)) ≤
      ∑ c, (reach p d (x c) (u c) + reach p d (x c) (v c)) := by
  sorry

theorem squareColumn [Fintype I] [Fintype A] (p : I → ℝ) (hp : Law p) (d : A → A → ℝ) (hd : Dist d)
    (x : I → A) (u : A) (t : ℝ) :
    col p d x + 4*t*reach p d x u ≤ 2*reach p d x u + 2*t^2 * ∑ a, d u a := by
  sorry

theorem occupied [Fintype I] {C : Type} [Fintype C] [Fintype A] (p : I → ℝ) (hp : Law p)
    (d : A → A → ℝ) (hd : Dist d) (x : C → I → A) (u : C → A) (gap : A) (t : ℝ) :
    (∑ c, col p d (x c)) +
      4*t*(∑ c, if u c = gap then 0 else reach p d (x c) (u c)) ≤
    2*(∑ c, reach p d (x c) (u c)) +
      2*t^2*(∑ c, if u c = gap then 0 else ∑ a, d (u c) a) := by
  sorry

theorem directions [Fintype I] (p : I → ℝ) (hp : Law p) (d f : I → I → ℝ)
    (cover : ∀ i j, d i j ≤ f i j + f j i) :
    pairs p d ≤ 2 * pairs p f := by
  sorry

theorem density [Fintype I] (p : I → ℝ) (hp : Law p) (d f : I → I → ℝ) (h : I → ℝ)
    (cover : ∀ i j, d i j ≤ f i j + f j i)
    (out : ℝ) (positive : 0 < avg p h) (w : 0 ≤ pairs p d)
    (bill : ∀ i (t : ℝ), out + 4*t*avg p (f i) ≤ 2*avg p (d i) + 2*t^2*h i) :
    out ≤ 2*pairs p d - (pairs p d)^2 / (2*avg p h) := by
  sorry

theorem productDist {K : Type} [Fintype K] (d : A → A → ℝ) (e : List A → List A → ℝ)
    (hd : Dist d) (he : Dist e) :
    Dist (discrepancy (K := K) d e) := by
  sorry

theorem transfer [Fintype I] (p : I → ℝ) (hp : Law p) (m : A → A → ℝ) (hm : Dist m)
    (a P Q : A) (x : I → A) (cost : I → ℝ) (bound : I → ℝ)
    (first : ∀ i, m a (x i) ≤ cost i)
    (second : ∀ i, m Q (x i) ≤ bound i)
    (E : I → ℝ) (extend : ∀ i, E i ≤ m a (x i) + m P (x i)) :
    avg p E ≤ avg p cost + avg p bound + m P Q := by
  sorry

theorem slotSteps {n : ℕ} (edge : ℕ → ℕ → ℕ → ℝ) (pot : ℕ → ℕ → ℝ)
    (path : ℕ → ℕ) (start : pot 0 (path 0) = 0)
    (step : ∀ i, i < n → pot i (path i) + edge i (path i) (path (i+1)) ≤
      pot (i+1) (path (i+1))) :
    (∑ i ∈ range n, edge i (path i) (path (i+1))) ≤ pot n (path n) := by
  sorry

theorem stability (m : A → A → ℝ) (a P Q : A)
    (d α L : ℝ) (maximum : m P Q - L*(m a Q - d) ≤ α)
    (actual : ℝ) (projection : m a Q = actual) :
    m P Q ≤ α + L*(actual-d) := by
  sorry

theorem direct [Fintype I] (p : I → ℝ) (hp : Law p) (d E : I → I → ℝ) (γ out : ℝ)
    (spoke : ∀ i, out ≤ 2*avg p (d i))
    (both : ∀ i j, out + γ*d i j ≤ E i j) :
    out ≤ 2*pairs p d - pairs p (fun i j =>
      gain γ (d i j) (avg p (d i)) (avg p (d j)) (E i j)) := by
  sorry

theorem reliable [Fintype I] (p : I → ℝ) (hp : Law p) (d Q E α : I → I → ℝ) (γ L out : ℝ)
    (spoke : ∀ i, out ≤ 2*avg p (d i))
    (both : ∀ i j, out + γ*d i j ≤ E i j)
    (lower : ∀ i j, d i j ≤ Q i j) (non : 0 ≤ L)
    (transferFee : ∀ i j, E i j ≤ avg p (Q i) + avg p (Q j) + α i j + L*(Q i j-d i j)) :
    out + pairs p (fun i j => stable γ (d i j) (α i j)) ≤
      2*pairs p Q + L*(pairs p Q - pairs p d) := by
  sorry

theorem ratio (out W V H L : ℝ) (non : 0 ≤ L) (pos : 0 < W) (save : 0 ≤ H)
    (one : out ≤ 2*W) (two : out + H ≤ 2*V + L*(V-W)) :
    out ≤ (2 - 2*H/((2+L)*W + H))*V := by
  sorry

theorem subTwo (W H L ρ : ℝ) (pos : 0 < W) (non : 0 ≤ L) (rate : 0 < ρ)
    (many : ρ * W ≤ H) :
    2 - 2*H/((2+L)*W + H) ≤ 2 - 2*ρ/(2+L+ρ) ∧ 2 - 2*ρ/(2+L+ρ) < 2 := by
  sorry

theorem preserve (b : G) (g : A) (rows : List I) (unique : rows.Nodup)
    (T : List (Frame G A I)) (i : I) (hi : i ∈ rows) :
    visible b g (view i (merged b g rows T)) = visible b g (extension b i T) := by
  sorry

theorem pin (j k h fee : ℕ) (small : fee < h)
    (left : j*(h+1) ≤ k*(h+1) + fee) (right : k*(h+1) ≤ j*(h+1) + fee) :
    j = k := by
  sorry

theorem separated (d h c m : ℝ) (far : 3*d ≤ h) (via : m ≤ d+c)
    (mpos : 0 ≤ m)
    (counts : c < h → ∃ f u : ℝ, 0 ≤ u ∧ d+f+u ≤ c ∧ m ≤ 2*f+u) :
    d ≤ c ∧ m ≤ 2*(c-d) := by
  sorry

end GuideSPChallenge
