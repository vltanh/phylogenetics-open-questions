module

public import Mathlib

@[expose] public section

namespace DiscoErrors

open MeasureTheory

inductive DiscoErrors.Tree (A : Type*) where
  | leaf (x : A)
  | node (l r : DiscoErrors.Tree A)

def leaves {A : Type*} : DiscoErrors.Tree A → List A
  | .leaf x => [x]
  | .node l r => leaves l ++ leaves r

def speciesSet {A B : Type*} [DecidableEq A] (species : B → A) (G : DiscoErrors.Tree B) : Finset A :=
  (leaves G |>.map species).toFinset

inductive NoLoss {A B : Type*} (species : B → A) : DiscoErrors.Tree A → DiscoErrors.Tree B → Prop
  | copy (g : B) : NoLoss species (.leaf (species g)) (.leaf g)
  | speciation {T U : DiscoErrors.Tree A} {G H : DiscoErrors.Tree B} :
      NoLoss species T G → NoLoss species U H → NoLoss species (.node T U) (.node G H)
  | duplication {T : DiscoErrors.Tree A} {G H : DiscoErrors.Tree B} :
      NoLoss species T G → NoLoss species T H → NoLoss species T (.node G H)

inductive Reorder {A : Type*} : DiscoErrors.Tree A → DiscoErrors.Tree A → Prop
  | leaf (x : A) : Reorder (.leaf x) (.leaf x)
  | join {x y u v : DiscoErrors.Tree A} :
      Reorder x u → Reorder y v → Reorder (.node x y) (.node u v)
  | swap {x y u v : DiscoErrors.Tree A} :
      Reorder x u → Reorder y v → Reorder (.node x y) (.node v u)

inductive RootStep {A : Type*} : DiscoErrors.Tree A → DiscoErrors.Tree A → Prop
  | order {x y : DiscoErrors.Tree A} : Reorder x y → RootStep x y
  | leftToRight (x y z : DiscoErrors.Tree A) :
      RootStep (.node (.node x y) z) (.node x (.node y z))
  | rightToLeft (x y z : DiscoErrors.Tree A) :
      RootStep (.node x (.node y z)) (.node (.node x y) z)

noncomputable def process {A B : Type*} [DecidableEq A] (species : B → A) :
    DiscoErrors.Tree B → DiscoErrors.Tree B × List (DiscoErrors.Tree B)
  | .leaf x => (.leaf x, [])
  | .node l r => by
      classical
      let (a, doneL) := process species l
      let (b, doneR) := process species r
      exact if Disjoint (speciesSet species l) (speciesSet species r) then
        (.node a b, doneL ++ doneR)
      else if (speciesSet species a).card ≤ (speciesSet species b).card then
        (b, a :: (doneL ++ doneR))
      else
        (a, b :: (doneL ++ doneR))

noncomputable def outputs {A B : Type*} [DecidableEq A] (species : B → A)
    (gene : DiscoErrors.Tree B) : List (DiscoErrors.Tree B) :=
  let (keep, done) := process species gene
  keep :: done

def clades {A : Type*} [DecidableEq A] : DiscoErrors.Tree A → List (Finset A)
  | .leaf x => [{x}]
  | .node l r => speciesSet id (.node l r) :: (clades l ++ clades r)

def mapTree {A B : Type*} (f : A → B) : DiscoErrors.Tree A → DiscoErrors.Tree B
  | .leaf x => .leaf (f x)
  | .node l r => .node (mapTree f l) (mapTree f r)

def displays {A : Type*} [DecidableEq A] (T : DiscoErrors.Tree A) (a b c d : A) : Prop :=
  ∃ C ∈ clades T, (a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨
                    (a ∉ C ∧ b ∉ C ∧ c ∈ C ∧ d ∈ C)

noncomputable def integralOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) (f : Ω → ℝ) : ℝ :=
  ∫ z in E, f z ∂μ

end DiscoErrors

namespace DiscoErrorsChallenge

open DiscoErrors
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Theorem 1, raw population margin under copy-bounded errors. -/
theorem rawMargin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (measE : MeasurableSet E) (D C B : Ω → ℝ)
    (intD : Integrable D μ) (intC : Integrable C μ) (intB : Integrable B μ)
    (good : ∀ z ∉ E, D z = C z) (bad : ∀ z ∈ E, -(B z) ≤ D z) :
    integralOn μ Eᶜ C - integralOn μ E B ≤ ∫ z, D z ∂μ := by
  sorry

/-- Theorem 1, one rival's sample probability with bounded independent loci. -/
theorem rawTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (positiveM : 0 < m)
    (D : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (D i))
    (indep : iIndepFun (fun i z => D i z) μ)
    (b δ : ℝ) (cap : 0 < b) (margin : 0 < δ)
    (bounded : ∀ i z, |D i z| ≤ b) (means : ∀ i, δ ≤ ∫ z, D i z ∂μ) :
    (μ {z | (∑ i, D i z) ≤ 0}).toReal ≤
      Real.exp (-((m : ℝ)*δ^2)/(2*b^2)) := by
  sorry

/-- Theorem 2, the common three-point envelope for all rivals on one quartet. -/
theorem normalizedTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (G E : Fin m → Ω → Bool)
    (meas : ∀ i, Measurable (fun z => (G i z, E i z)))
    (indep : iIndepFun (fun i z => (G i z, E i z)) μ)
    (disjoint : ∀ i z, G i z = true → E i z = false)
    (g e : ℝ) (nonneg : 0 ≤ e) (margin : e < g) (mass : g+e ≤ 1)
    (good : ∀ i, (μ {z | G i z = true}).toReal = g)
    (bad : ∀ i, (μ {z | E i z = true}).toReal = e) :
    (μ {z | (∑ i, (if G i z then (1 : ℤ) else if E i z then -1 else 0)) ≤ 0}).toReal
      ≤ (1 - (Real.sqrt g - Real.sqrt e)^2)^m := by
  sorry

/-- Lemma 3, arbitrary rooting with pure duplication and ordinary
overlap tags. Each output is a single-copy restriction and at least
one retains all species. -/
theorem noLossRooting {A B : Type*} [DecidableEq A]
    (species : B → A) (T : DiscoErrors.Tree A) (G H : DiscoErrors.Tree B)
    (unique : (leaves T).Nodup) (gene : NoLoss species T G)
    (rooting : Relation.ReflTransGen RootStep G H) :
    (∃ out ∈ outputs species H, speciesSet species out = speciesSet id T) ∧
    ∀ out ∈ outputs species H,
      ((leaves out).map species).Nodup ∧ speciesSet species out ⊆ speciesSet id T ∧
      ∀ a b c d : A, [a,b,c,d].Nodup →
        a ∈ speciesSet species out → b ∈ speciesSet species out →
        c ∈ speciesSet species out → d ∈ speciesSet species out →
        (displays (mapTree species out) a b c d ↔ displays T a b c d) := by
  sorry

/-- Theorem 4, a loss-free population envelope survives sufficiently
small positive contamination with the coupled copy-count budget. -/
theorem smallLossMargin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Set Ω) (measM : MeasurableSet M)
    (D B : Ω → ℝ) (intD : Integrable D μ) (intB : Integrable B μ)
    (sound : ∀ z ∉ M, 1 ≤ D z) (loss : ∀ z ∈ M, -(B z) ≤ D z)
    («λ» u H : ℝ) (n : ℕ)
    (bound : integralOn μ M (fun z => 1+B z) ≤ 2*u*(n:ℝ)*H*Real.exp (2*«λ»*H)) :
    1 - 2*u*(n:ℝ)*H*Real.exp (2*«λ»*H) ≤ ∫ z, D z ∂μ := by
  sorry

/-- Internode averages are stable under bounded numerator and denominator
changes whenever the observed denominator stays positive. -/
theorem internodeTransfer (K K' S S' R β : ℝ)
    (positive : β < K) (nonnegative : 0 ≤ R)
    (dmin : 0 ≤ S/K) (dmax : S/K ≤ R)
    (den : |K'-K| ≤ β) (centered : |(S'-S)-(S/K)*(K'-K)| ≤ 2*R*β) :
    |S'/K' - S/K| ≤ 2*R*β/(K-β) := by
  sorry

end DiscoErrorsChallenge
