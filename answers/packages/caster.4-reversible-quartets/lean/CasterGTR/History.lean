module

public import CasterGTR.Observations
public import Wastral.Length.Evaluation
public import Wastral.Basic.Probability.ExponentialIntegrals

/-!
# Binary species quartets with constant population rates

The cherry separates from the other ingroup tip at height τ. The outgroup joins
at height τ + T. All ancestral populations have rate r. The terminal populations
have rates v. The ingroup and cherry waiting times are independent of the
coalescent above the root.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Wastral

namespace CasterGTR.History

abbrev Raw := Fin 3 × (Leaves → ℝ) × ℝ
abbrev Late := Fin 3 × Sources
abbrev Trial := ℝ × ℝ × Late
abbrev Draw := ℝ × Trial

def late : Measure Late := (uniformOn Set.univ).prod sourcesLaw
def trial : Measure Trial := (expMeasure 3).prod ((expMeasure 1).prod late)
def law : Measure Draw := (expMeasure 1).prod trial

instance : IsProbabilityMeasure late := by unfold late; infer_instance
instance : IsProbabilityMeasure trial := by
  unfold trial; infer_instance
instance : IsProbabilityMeasure law := by
  unfold law; infer_instance

def shift (s : Leaves → ℝ) (i : Leaves) (x : ℝ) : Leaves → ℝ :=
  fun j => s j + if j = i then x else 0

def ingroup (s : Leaves → ℝ) (o : Leaves) (x : ℝ) : Leaves → ℝ :=
  fun j => s j + if j = o then 0 else x

def attach (g : Raw) (s : Leaves → ℝ) (x : ℝ) : Raw :=
  (g.1, s + g.2.1, x + g.2.2)

/-- The two remaining singletons gain the next waiting time. The lineage
left after that merger gets both final branches at the suppressed root. -/
def lastThree (q : Fin 3) (i j : Leaves) (r : ℝ) (ω : Sources) : Raw :=
  let u := r * ω.clock 2 1
  let t := 2*r * ω.clock 2 0
  let last := ω.pick3 2
  (q, fun k => if k = i then u + (if last = 1 then t else 0)
          else if k = j then u + (if last = 2 then t else 0) else 0,
   u + if last = 0 then t else 0)

/-- The choice among six possible first pairs determines the unrooted
split and which of its sides merges first. -/
def lastFour (o : Leaves) (r : ℝ) (ω : Sources) : Raw :=
  let q : Fin 3 := Fin.ofNat 3 (ω.pick4 2).val
  let first := (ω.pick4 2).val < 3
  let i := if first then o else mate o (q+1)
  let j := if first then mate o q else mate o (q+2)
  attach (lastThree q i j r ω) (fun _ => r * ω.clock 2 2) 0

/-- Completion after a first merger. The ingroup has time t left.
Its remaining singleton is the tip paired with o in split q. -/
def finish (o : Leaves) (q : Fin 3) (s : Leaves → ℝ) (x r t v : ℝ)
    (ω : Sources) : Raw :=
  let j := mate o q
  if v < t then
    (q, shift (shift s j (r*v)) o (r*(t-v)+2*r*ω.clock 2 0), x + r*v)
  else attach (lastThree q o j r ω) (shift s j (r*t)) (x + r*t)

/-- No merger in the cherry population. The exponential clocks at u and v
have rates three and one. The pair determining q is uniform. -/
def boundary (o : Leaves) (s : Leaves → ℝ) (r T : ℝ) (a : Trial) : Raw :=
  let u := a.1
  let v := a.2.1
  let q := a.2.2.1
  let ω := a.2.2.2
  if u < T then finish o q (ingroup s o (r*u)) 0 r (T-u) v ω
  else attach (lastFour o r ω) (ingroup s o (r*T)) 0

def tips (o : Leaves) (v : Leaves → ℝ) (τ T : ℝ) : Leaves → ℝ :=
  shift (fun i => v i * τ) o (v o * T)

def width (τ : ℝ) (n : ℕ) : ℝ := τ / ((n : ℝ) + 2)

/-- If the two cherry lineages coalesce in their own population, the
resulting internal edge begins at that time. Otherwise both reach τ. -/
def draw (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h : ℝ) (a : Draw) : Raw :=
  let q : Fin 3 := if b then 0 else 1
  let s := fun i => if i = o then v i * (τ+T) else
    if i = mate o q then v i * τ else v i * (τ-h) + r * min a.1 h
  if a.1 < h then finish o q s (r*(h-a.1)) r T a.2.2.1 a.2.2.2.2
  else boundary o s r T a.2

end CasterGTR.History
