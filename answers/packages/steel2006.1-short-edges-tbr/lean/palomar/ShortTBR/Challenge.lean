module
public import Mathlib

@[expose] public noncomputable section
namespace ShortTBR

abbrev Edges := Finset (ℕ × ℕ)
abbrev Pattern (n : ℕ) := Finset (Fin n)

def vertices (n : ℕ) : Finset ℕ := Finset.range (2*n-2)

def adjacent (g : Edges) (a b : ℕ) : Prop := (a,b) ∈ g ∨ (b,a) ∈ g

def Tree (n : ℕ) (g : Edges) : Prop :=
  (∀ e ∈ g, e.1 < e.2 ∧ e.1 ∈ vertices n ∧ e.2 ∈ vertices n) ∧
  (∀ a ∈ vertices n, ∀ b ∈ vertices n, Relation.ReflTransGen (adjacent g) a b) ∧
  g.card + 1 = (vertices n).card ∧
  ∀ i ∈ vertices n, (g.filter (fun e => e.1 = i ∨ e.2 = i)).card = if i < n then 1 else 3

def oneSide (n : ℕ) (g : Edges) (e : ℕ × ℕ) : Pattern n := by
  classical
  exact Finset.univ.filter fun i => Relation.ReflTransGen (adjacent (g.erase e)) e.1 i.val

/-- Both sides of every leaf-labelled split. -/
def splits (n : ℕ) (g : Edges) : Finset (Pattern n) :=
  let h := g.image (oneSide n g)
  h ∪ h.image (fun s => Finset.univ \ s)

def restrictedSplits {n : ℕ} (s : Pattern n) (g : Edges) : Finset (Pattern n) :=
  ((splits n g).image (fun a => a ∩ s)).filter fun a => a.Nonempty ∧ a ≠ s

/-- Distinct topologies sharing a cut with the same two (suppressed) components.
This includes pendant cuts and therefore SPR moves. -/
def TBR (n : ℕ) (g h : Edges) : Prop :=
  Tree n g ∧ Tree n h ∧ splits n g ≠ splits n h ∧
  ∃ s ∈ (splits n g ∩ splits n h),
    restrictedSplits s g = restrictedSplits s h ∧
    restrictedSplits (Finset.univ \ s) g = restrictedSplits (Finset.univ \ s) h

def tipPattern (n : ℕ) (a : Finset ℕ) : Pattern n :=
  Finset.univ.filter fun i => i.val ∈ a

def flips (g : Edges) (a : Finset ℕ) : ℕ := by
  classical
  exact (g.filter fun e => ¬ (e.1 ∈ a ↔ e.2 ∈ a)).card

def score {n : ℕ} (g : Edges) (t : Pattern n) : ℕ :=
  sInf {k : ℕ | ∃ a ⊆ vertices n, tipPattern n a = t ∧ flips g a = k}

/-- Sum out all internal bits from the stationary CFN joint law. -/
def siteMass {n : ℕ} (p : ℝ) (g : Edges) (t : Pattern n) : ℝ := by
  classical
  exact ∑ a ∈ (vertices n).powerset, if tipPattern n a = t then
      (1/2 : ℝ) * p^(flips g a) * (1-p)^(g.card-flips g a) else 0

def difference {n : ℕ} (g h : Edges) (t : Pattern n) : ℝ :=
  (score h t : ℝ) - score g t

def meanGap (n : ℕ) (p : ℝ) (g h : Edges) : ℝ :=
  ∑ t : Pattern n, siteMass p g t * difference g h t

def lossRisk (n m : ℕ) (p : ℝ) (g : Edges) : ℝ := by
  classical
  exact ∑ y : Fin m → Pattern n, if ∃ h, TBR n g h ∧
      (∑ i : Fin m, score h (y i)) ≤ ∑ i : Fin m, score g (y i) then
      ∏ i : Fin m, siteMass p g (y i) else 0

/-- Stationary CFN joint mass when the edges have their own flip probabilities. -/
def weightedSiteMass {n : ℕ} (p : (ℕ × ℕ) → ℝ) (g : Edges) (t : Pattern n) : ℝ := by
  classical
  exact ∑ a ∈ (vertices n).powerset, if tipPattern n a = t then
    (1/2 : ℝ) * ∏ e ∈ g, if (e.1 ∈ a ↔ e.2 ∈ a) then 1-p e else p e
    else 0

def weightedMeanGap (n : ℕ) (p : (ℕ × ℕ) → ℝ) (g h : Edges) : ℝ :=
  ∑ t : Pattern n, weightedSiteMass p g t * difference g h t

def weightedLossRisk (n m : ℕ) (p : (ℕ × ℕ) → ℝ) (g : Edges) : ℝ := by
  classical
  exact ∑ y : Fin m → Pattern n, if ∃ h, TBR n g h ∧
      (∑ i : Fin m, score h (y i)) ≤ ∑ i : Fin m, score g (y i) then
      ∏ i : Fin m, weightedSiteMass p g (y i) else 0

end ShortTBR

namespace ShortTBRChallenge
open ShortTBR

theorem pointwise (n : ℕ) (hn : 4 ≤ n) (g h : Edges) (hm : TBR n g h) (t : Pattern n) :
    |difference g h t| ≤ 1 := by
  sorry

theorem positive_gap (n : ℕ) (hn : 4 ≤ n) (g h : Edges) (hm : TBR n g h)
    (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/400000) :
    p/2 ≤ meanGap n p g h := by
  sorry

theorem finite_sample (n m : ℕ) (hn : 4 ≤ n) (hm : 0 < m) (g : Edges) (hg : Tree n g)
    (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/400000) :
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*p/40) := by
  sorry

theorem bounded_ratio (n m K : ℕ) (hn : 4 ≤ n) (hm : 0 < m) (hK : 0 < K)
    (P : ℝ) (hP : 0 < P) (hsmall : P ≤ 1/(400000*(K:ℝ)^3))
    (g : Edges) (hg : Tree n g) (rates : (ℕ × ℕ) → ℝ)
    (hr : ∀ e ∈ g, P/K ≤ rates e ∧ rates e ≤ P) :
    (∀ h, TBR n g h → P/(2*K:ℝ) ≤ weightedMeanGap n rates g h) ∧
    weightedLossRisk n m rates g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*P/(40*(K:ℝ)^2)) := by
  sorry

end ShortTBRChallenge
