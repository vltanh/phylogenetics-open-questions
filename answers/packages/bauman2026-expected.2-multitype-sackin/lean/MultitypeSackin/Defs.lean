module

public import Mathlib

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
@[expose] public section

namespace MultitypeSackin

structure Model (d : ℕ) where
  rate : Fin d → ℝ
  child : Fin d → Fin d → Fin d → ℝ
  rate_pos : ∀ i, 0 < rate i
  child_nonneg : ∀ i j k, 0 ≤ child i j k
  child_mass : ∀ i, ∑ j, ∑ k, child i j k = 1

abbrev Leaf (d : ℕ) := Fin d × ℕ
abbrev Population (d : ℕ) := List (Leaf d)
abbrev Count (d : ℕ) := Fin d → ℕ

def populationCount {d : ℕ} (p : Population d) (j : Fin d) : ℕ :=
  (p.filter (fun leaf => leaf.1 == j)).length

def depthSum {d : ℕ} (p : Population d) (j : Fin d) : ℕ :=
  (p.map (fun leaf => if leaf.1 = j then leaf.2 else 0)).sum

def sackin {d : ℕ} (p : Population d) : ℕ := (p.map Prod.snd).sum

def split {d : ℕ} (p : Population d) (i : Fin p.length) (j k : Fin d) : Population d :=
  let h := (p.get i).2 + 1
  p.eraseIdx i.val ++ [(j,h),(k,h)]

noncomputable def choice {d : ℕ} (m : Model d) (p : Population d) (i : Fin p.length) : ℝ :=
  m.rate (p.get i).1 / (∑ j : Fin p.length, m.rate (p.get j).1)

noncomputable def expectation {d : ℕ} (m : Model d) (f : Population d → ℝ) :
    ℕ → Population d → ℝ
  | 0 => f
  | n+1 => fun p => ∑ i : Fin p.length, ∑ j, ∑ k,
      choice m p i * m.child (p.get i).1 j k * expectation m f n (split p i j k)

noncomputable def countProbability {d : ℕ} (m : Model d) (i₀ : Fin d)
    (steps : ℕ) (c : Count d) : ℝ :=
  expectation m (fun p => if populationCount p = c then 1 else 0) steps [(i₀,0)]

noncomputable def weightedDepth {d : ℕ} (m : Model d) (i₀ : Fin d)
    (steps : ℕ) (c : Count d) (j : Fin d) : ℝ :=
  expectation m (fun p => if populationCount p = c then depthSum p j else 0) steps [(i₀,0)]

def movedCount {d : ℕ} (c : Count d) (i j k : Fin d) : Count d :=
  fun x => c x - (if x = i then 1 else 0) + (if x = j then 1 else 0) +
    (if x = k then 1 else 0)

def countIndex (d steps : ℕ) : Finset (Count d) :=
  ((Finset.univ : Finset (Fin d → Fin (steps+2))).image (fun c i => (c i).val)).filter
    (fun c => ∑ i, c i = steps+1)

noncomputable def weight {d : ℕ} (m : Model d) (c : Count d) (i j k : Fin d) : ℝ :=
  m.child i j k * (m.rate i * c i / ∑ h, m.rate h * c h)

noncomputable def offspring {d : ℕ} (m : Model d) (j i : Fin d) : ℝ :=
  ∑ a, ∑ b, m.child i a b * ((if j = a then 1 else 0) + (if j = b then 1 else 0))

noncomputable def immigration {d : ℕ} (m : Model d) (j i : Fin d) : ℝ :=
  offspring m j i * m.rate i

noncomputable def growth {d : ℕ} (m : Model d) (j i : Fin d) : ℝ :=
  immigration m j i - if i = j then m.rate i else 0

def irreducible {d : ℕ} (m : Model d) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < offspring m b a) i j

structure Perron {d : ℕ} (m : Model d) where
  α : ℝ
  w : Fin d → ℝ
  v : Fin d → ℝ
  alphaPos : 0 < α
  positive : ∀ i, 0 < w i ∧ 0 < v i
  unit : ∑ i, v i = 1
  dualUnit : ∑ i, w i * v i = 1
  rightEq : ∀ j, ∑ i, growth m j i * v i = α * v j
  leftEq : ∀ i, ∑ j, w j * growth m j i = α * w i

noncomputable def coefficient {d : ℕ} {m : Model d} (P : Perron m) : ℝ :=
  (∑ j, ∑ i, P.w j * immigration m j i * P.v i) / P.α

noncomputable def branchWeight {d : ℕ} (m : Model d)
    (p q : Population d) : ℝ :=
  ∑ i : Fin p.length, ∑ j, ∑ k,
    if split p i j k = q then choice m p i * m.child (p.get i).1 j k else 0

def RunLaw {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : Model d) (i₀ : Fin d) (trees : ℕ → Ω → Population d) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ n p, MeasurableSet {ω | trees n ω = p}) ∧
  ∀ n (history : Fin (n+1) → Population d),
    μ {ω | ∀ j, trees j.val ω = history j} =
      ENNReal.ofReal ((if history 0 = [(i₀,0)] then 1 else 0) *
        ∏ j : Fin n, branchWeight m (history j.castSucc) (history j.succ))

noncomputable def normalizedSackin {d : ℕ} {Ω : Type}
    (trees : ℕ → Ω → Population d) (step : ℕ) (ω : Ω) : ℝ :=
  sackin (trees step ω) / ((step+1 : ℝ) * Real.log (step+1))

noncomputable def resetMeans (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | 1 => (0,0)
  | 2 => (2,1)
  | n+3 =>
    let prior := resetMeans a (n+2)
    let picked := (prior.1 + a * prior.2) / ((n+2 : ℝ) + a)
    (prior.1 + picked + 2, picked + 1)

noncomputable def harmonic (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹

noncomputable def correctionSummand (a : ℝ) (j : ℕ) : ℝ :=
  if j < 2 then 0 else
    let m := resetMeans a j
    a * (m.2 - m.1 / j) / (((j : ℝ) + a) * (j+1))

end MultitypeSackin
