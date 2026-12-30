import Mathlib

/- Standalone definitions and specifications; generated. -/

namespace CutAnomaly
open scoped BigOperators ENNReal

def indicator {ι : Type*} (pick : ι → Bool) (i : ι) : ℝ :=
  if pick i then 1 else 0

noncomputable def pairRate (c : ℝ) : ℝ := c * (c - 1) / 2

noncomputable def weightedHazard {ι : Type*} [Fintype ι]
    (q t : ι → ℝ) : ℝ := ∑ i, q i * t i

noncomputable def pathDensity {ι : Type*} [Fintype ι]
    (valid : Prop) (q t : ι → ℝ) : ℝ≥0∞ := by
  classical
  exact if valid then ENNReal.ofReal (Real.exp (-weightedHazard q t)) else 0

noncomputable def shortLength (ε : ℝ) : ℝ := -Real.log (1 - ε)
noncomputable def longLength (e Δ : ℝ) : ℝ := -e * Real.log (Δ / (8 * e))

abbrev Ranking := List ℕ

def below (a b : ℕ) : Bool := (a &&& b) == a

def leaves (n : ℕ) : List ℕ := (List.range n).map (fun i => 2 ^ i)

def merge (xs : List ℕ) (c : ℕ) : List ℕ :=
  c :: xs.filter (fun a => !(below a c))

def lineages (n : ℕ) (r : Ranking) (k : ℕ) : List ℕ :=
  (r.take k).foldl merge (leaves n)

def pairs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap (fun a => (xs.filter (fun b => a < b)).map (fun b => (a,b)))

def histories : ℕ → List ℕ → List Ranking
  | 0, _ => [[]]
  | k + 1, xs => (pairs xs).flatMap fun ab =>
      let c := ab.1 ||| ab.2
      (histories k (merge xs c)).map (fun r => c :: r)

def rankings (n : ℕ) : List Ranking :=
  if n = 0 then [] else histories (n-1) (leaves n)

def populations (n : ℕ) (s : Ranking) (e : ℕ) : List ℕ :=
  lineages n s (e+1)

def stateOK (n : ℕ) (s g : Ranking) (e j : ℕ) : Bool :=
  (lineages n g j).all (fun a => (populations n s e).any (below a))

def rate (n : ℕ) (s g : Ranking) (e j : ℕ) : ℕ :=
  ((populations n s e).map fun b =>
    ((lineages n g j).filter (fun a => below a b)).length.choose 2).sum

def allowed (n : ℕ) (s g : Ranking) (e j : ℕ) : Bool :=
  stateOK n s g e j && decide (j < g.length) &&
    (populations n s e).any (below (g[j]?.getD 0))

def transferQ (n : ℕ) (s g : Ranking) (e j k : ℕ) (x : ℚ) : ℚ :=
  if j ≤ k ∧ stateOK n s g e j = true ∧
      ((List.range (k-j)).map (· + j)).all (allowed n s g e) = true then
    let qs := ((List.range (k-j+1)).map (· + j)).map (rate n s g e)
    (qs.map fun q => x ^ q / ((qs.filter (· != q)).foldl
        (fun a r => a * ((r : ℚ) - (q : ℚ))) 1)).sum
  else 0

def rootWeightQ (n j : ℕ) : ℚ :=
  ((((List.range (n-j-1)).map (· + 2)).map fun k =>
    (k.choose 2 : ℚ)).prod)⁻¹

def probabilityQ (n : ℕ) (s g : Ranking) (x : ℕ → ℚ) : ℚ :=
  let initial := (List.range n).map (fun j => if j = 0 then (1 : ℚ) else 0)
  let final := (List.range (n-2)).foldl (fun ps e =>
    (List.range n).map fun k =>
      ((List.range (k+1)).map fun j =>
        (ps[j]?.getD 0) * transferQ n s g e j k (x e)).sum) initial
  ((List.range n).map fun j => rootWeightQ n j * (final[j]?.getD 0)).sum

/-- Literal matching-lineage counts in each ancestral population cut. -/
def cutWord (n : ℕ) (s : Ranking) (e : ℕ) : List ℕ :=
  (List.range e).map fun j =>
    let p := ((lineages n s e).find? (below (s[j]?.getD 0))).getD 0
    ((lineages n s j).filter (fun a => below a p)).length - 1

def descending : List ℕ → Bool
  | a :: b :: rest => decide (b ≤ a) && descending (b :: rest)
  | _ => true

def cutPass (n : ℕ) (s : Ranking) : Bool :=
  ((List.range (n-2)).map fun e => descending (cutWord n s (e+1))).all id

/-- The older sibling-population MP condition, for comparison only. -/
def localWord (n : ℕ) (s : Ranking) (j : ℕ) : List ℕ :=
  let c := s[j]?.getD 0
  let children := (lineages n s j).filter (fun a => below a c)
  ((List.range j).filter (fun k => below (s[k]?.getD 0) c)).map fun k =>
    let p := (children.find? (below (s[k]?.getD 0))).getD 0
    ((lineages n s k).filter (fun a => below a p)).length - 1

def allLocalMP (n : ℕ) (s : Ranking) : Bool :=
  ((List.range (n-1)).map fun j => descending (localWord n s j)).all id

def sixSpecies : Ranking := [3,12,28,35,63]
def sixRival : Ranking := [12,3,28,35,63]
def sixParameters : ℕ → ℚ := fun e => if e = 2 then 1/100 else 999/1000

def recipeParameters : ℕ → ℚ :=
  fun e => if e = 2 then 1/5159780352 else 51839/51840

end CutAnomaly

namespace CutAnomalyChallenge
open CutAnomaly MeasureTheory
open scoped BigOperators ENNReal

theorem fractional_selection_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℝ) (pick : ι → Bool) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hin : ∀ i, pick i = true → t ≤ a i)
    (hout : ∀ i, pick i = false → a i ≤ t)
    (hmass : (∑ i, w i) = ∑ i, indicator pick i) :
    (∑ i, w i * a i) ≤ ∑ i, indicator pick i * a i := by
  sorry

theorem prefix_selection_bound {N : ℕ} (a w : Fin N → ℝ) (k : Fin N)
    (ha : Antitone a) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hmass : (∑ i, w i) = ∑ i, indicator (fun i : Fin N => decide (i < k)) i) :
    (∑ i, w i * a i) ≤
      ∑ i, indicator (fun i : Fin N => decide (i < k)) i * a i := by
  sorry

theorem admissible_prefix_bound {N : ℕ} (a : Fin N → ℝ) (k : Fin N)
    (selected : Finset (Fin N)) (ha : Antitone a)
    (hcard : selected.card = k.val) :
    (∑ i ∈ selected, a i) ≤ ∑ i ∈ Finset.Iio k, a i := by
  sorry

theorem population_rate_telescope (c : ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, (c - 1 - (j : ℝ))) =
      pairRate c - pairRate (c - (d : ℝ)) := by
  sorry

theorem forest_rate_telescope {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (d : ι → ℕ) :
    (∑ i, pairRate (c i - (d i : ℝ))) =
      (∑ i, pairRate (c i)) -
      ∑ i, ∑ j ∈ Finset.range (d i), (c i - 1 - (j : ℝ)) := by
  sorry

theorem prefix_hazard_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℝ) (pick : ι → Bool) (t Q : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hin : ∀ i, pick i = true → t ≤ a i)
    (hout : ∀ i, pick i = false → a i ≤ t)
    (hmass : (∑ i, w i) = ∑ i, indicator pick i) :
    Q - (∑ i, indicator pick i * a i) ≤ Q - ∑ i, w i * a i := by
  sorry

theorem density_domination {ι : Type*} [Fintype ι]
    (validS validG : Prop) (qS qG duration : ι → ℝ)
    (hvalid : validG → validS)
    (hduration : ∀ i, 0 ≤ duration i)
    (hrate : validG → ∀ i, qS i ≤ qG i) :
    pathDensity validG qG duration ≤ pathDensity validS qS duration := by
  sorry

theorem integrated_density_domination {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) (validS validG : Ω → Prop)
    (qS qG duration : Ω → ι → ℝ)
    (hvalid : ∀ ω, validG ω → validS ω)
    (hduration : ∀ ω i, 0 ≤ duration ω i)
    (hrate : ∀ ω, validG ω → ∀ i, qS ω i ≤ qG ω i) :
    (∫⁻ ω, pathDensity (validG ω) (qG ω) (duration ω) ∂μ) ≤
      ∫⁻ ω, pathDensity (validS ω) (qS ω) (duration ω) ∂μ := by
  sorry

theorem exclusive_region_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ≥0∞) (hg : Measurable g) (hpoint : ∀ ω, g ω + h ω ≤ f ω) :
    (∫⁻ ω, g ω ∂μ) + (∫⁻ ω, h ω ∂μ) ≤ ∫⁻ ω, f ω ∂μ := by
  sorry

theorem adjacent_exchange_gain (C R a b : ℝ)
    (hC : 0 < C) (hab : a < b) (hRb : b < R) :
    C / (R - b) - C / (R - a) =
      C * (b - a) / ((R - a) * (R - b)) ∧
      C / (R - a) < C / (R - b) := by
  sorry

theorem short_length_bound (ε : ℝ) (h0 : 0 < ε) (hhalf : ε ≤ 1/2) :
    0 < shortLength ε ∧ shortLength ε ≤ 2 * ε := by
  sorry

theorem long_completion_budget (e Δ : ℝ) (he : 0 < e) (hΔ : 0 < Δ) :
    e * Real.exp (-longLength e Δ / e) = Δ / 8 := by
  sorry

theorem finite_witness_budget (Δ B m ε bad pS pG qS qG : ℝ)
    (hΔ : 0 < Δ) (hB : 0 < B) (hm : 0 < m)
    (hε : ε = Δ / (16 * B * m))
    (hbad : bad ≤ 2 * B * m * ε + Δ / 8)
    (hgap : qG - qS = Δ)
    (hS : pS ≤ qS + bad) (hG : qG - bad ≤ pG) :
    Δ / 2 ≤ pG - pS := by
  sorry

theorem six_cut_obstruction :
    sixSpecies ∈ rankings 6 ∧ sixRival ∈ rankings 6 ∧
    allLocalMP 6 sixSpecies = true ∧
    cutWord 6 sixSpecies 3 = [1,2,1] ∧ cutPass 6 sixSpecies = false := by
  sorry

theorem six_exact_probabilities :
    probabilityQ 6 sixSpecies sixSpecies sixParameters =
      275076877716446503617654181951954037 / 10000000000000000000000000000000000000 ∧
    probabilityQ 6 sixSpecies sixRival sixParameters =
      408701375631491463192367091535704037 / 10000000000000000000000000000000000000 ∧
    probabilityQ 6 sixSpecies sixRival sixParameters -
      probabilityQ 6 sixSpecies sixSpecies sixParameters =
      106899598332035967659770327667 / 8000000000000000000000000000000 := by
  sorry

theorem six_recipe_margin :
    (∀ e : Fin 4, 0 < recipeParameters e ∧ recipeParameters e < 1) ∧
    1/144 ≤ probabilityQ 6 sixSpecies sixRival recipeParameters -
      probabilityQ 6 sixSpecies sixSpecies recipeParameters := by
  sorry

end CutAnomalyChallenge
