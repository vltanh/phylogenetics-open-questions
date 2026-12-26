module

public import CamusCollapse.Main

@[expose] public noncomputable section

namespace CamusCollapseChallenge

open CamusCollapse Finset Filter
open scoped BigOperators Classical Topology

theorem atomDist (i : Label) : distribution (atom i) := by
  exact CamusCollapse.atomDist i

theorem mixedLaw (p u : Vector) (η : ℝ) (hp : distribution p) (hu : distribution u)
    (hη : 0 ≤ η) (hη' : η ≤ 1) : distribution (contaminated p η u) := by
  exact CamusCollapse.mixedLaw p u η hp hu hη hη'

theorem gapRange (p u : Vector) (t η : ℝ) (i j : Label) (hu : distribution u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η) :
    (1 - η) * gap t p i j - (1 + t) * η ≤ gap t (contaminated p η u) i j ∧
    gap t (contaminated p η u) i j ≤ (1 - η) * gap t p i j + (1 - t) * η := by
  exact CamusCollapse.gapRange p u t η i j hu ht ht' hη

theorem twoMargins (p u : Vector) (t η g : ℝ) (hu : distribution u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h01 : p 1 ≤ p 0) (hg : g ≤ (1 - η) * gap t p 1 2 - (1 + t) * η) :
    g ≤ gap t (contaminated p η u) 0 2 ∧ g ≤ gap t (contaminated p η u) 1 2 := by
  exact CamusCollapse.twoMargins p u t η g hu ht ht' hη hη' h01 hg

theorem oneMargins (p u : Vector) (t η g : ℝ) (hu : distribution u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η)
    (h₁ : g ≤ (1 - η) * (p 0 - p 1) - η) (h₂ : g ≤ (1 - η) * (p 0 - p 2) - η)
    (h₃ : g ≤ -((1 - η) * gap t p 1 2 + (1 - t) * η))
    (h₄ : g ≤ -((1 - η) * gap t p 2 1 + (1 - t) * η)) :
    g ≤ contaminated p η u 0 - contaminated p η u 1 ∧
    g ≤ contaminated p η u 0 - contaminated p η u 2 ∧
    g ≤ -gap t (contaminated p η u) 1 2 ∧ g ≤ -gap t (contaminated p η u) 2 1 := by
  exact CamusCollapse.oneMargins p u t η g hu ht ht' hη h₁ h₂ h₃ h₄

theorem pair_iff (t : ℝ) (f : Vector) (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    allKeep t f {0, 1} ↔ paired t f := by
  exact CamusCollapse.pair_iff t f ht ht' hf

theorem single_iff (t : ℝ) (f : Vector) (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    allKeep t f {0} ↔ single t f := by
  exact CamusCollapse.single_iff t f ht ht' hf

theorem uniformSingle (t η : ℝ) (p : Vector) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hp : distribution p) :
    stableUnder t p η {0} ↔
      η < (1 - η) * (p 0 - p 1) ∧ η < (1 - η) * (p 0 - p 2) ∧
      (1 - η) * gap t p 1 2 + (1 - t) * η ≤ 0 ∧
      (1 - η) * gap t p 2 1 + (1 - t) * η ≤ 0 := by
  exact CamusCollapse.uniformSingle t η p ht ht' hη hη' hp

theorem two_label_contamination (t η : ℝ) (p : Vector)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : distribution p) (h12 : p 1 ≤ p 0) (h23 : p 2 < p 1)
    (hgap : 0 < gap t p 1 2) :
    stableUnder t p η {0, 1} ↔ η < gap t p 1 2 / (gap t p 1 2 + 1 + t) := by
  exact CamusCollapse.two_label_contamination t η p ht₀ ht₁ hη₀ hη₁ hp h12 h23 hgap

theorem one_label_contamination (t η w : ℝ) (p : Vector)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : distribution p) (h12 : w < p 0) (hw₁ : p 1 = w) (hw₂ : p 2 = w) :
    stableUnder t p η {0} ↔
      η < (1 - η) * (p 0 - w) ∧ (1 - t) * η ≤ 2 * t * (1 - η) * w := by
  exact CamusCollapse.one_label_contamination t η w p ht₀ ht₁ hη₀ hη₁ hp h12 hw₁ hw₂

theorem cutoff_retention_odds (η a b τ : ℝ)
    (hη₀ : 0 < η) (hη₁ : η < 1) (ha : 0 < a) (hb : 0 ≤ b)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    retainedError η a b < τ ↔ b / a < τ / (1 - τ) * ((1 - η) / η) := by
  exact CamusCollapse.cutoff_retention_odds η a b τ hη₀ hη₁ ha hb hτ₀ hτ₁

theorem oneTrial (f Z : Vector) (a g : ℝ) (hf : distribution f)
    (hb : ∀ i, a ≤ Z i ∧ Z i ≤ a + 2) (hg : 0 ≤ g) (hm : g ≤ ∑ i, f i * Z i) :
    ∑ i, f i * Real.exp (-g * Z i) ≤ Real.exp (-(g^2)/2) := by
  exact CamusCollapse.oneTrial f Z a g hf hb hg hm

theorem jointLaw (k : ℕ) (ρ : ℝ) (f : Vector) (hf : distribution f) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    (∀ x : Fin k → Option Label, 0 ≤ mass ρ f x) ∧
    ∑ x : Fin k → Option Label, mass ρ f x = 1 := by
  exact CamusCollapse.jointLaw k ρ f hf hr hr'

theorem sampleTail (k : ℕ) (ρ : ℝ) (f Z : Vector) (a g : ℝ) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hb : ∀ i, a ≤ Z i ∧ Z i ≤ a + 2)
    (hg : 0 ≤ g) (hm : g ≤ ∑ i, f i * Z i) :
    (∑ x : Fin k → Option Label,
      if (∑ i, counts x i * Z i) ≤ 0 then mass ρ f x else 0) ≤ tailFactor ρ g ^ k := by
  exact CamusCollapse.sampleTail k ρ f Z a g hf hr hr' hb hg hm

theorem gapTail (k : ℕ) (ρ t g : ℝ) (f : Vector) (i j : Label)
    (hf : distribution f) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hg : 0 ≤ g) (hm : g ≤ gap t f i j) :
    (∑ x : Fin k → Option Label, if gap t (counts x) i j ≤ 0 then mass ρ f x else 0)
      ≤ tailFactor ρ g ^ k := by
  exact CamusCollapse.gapTail k ρ t g f i j hf hr hr' ht ht' hg hm

theorem pairRisk (k : ℕ) (ρ t g : ℝ) (f : Vector) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 ≤ g)
    (h₁ : g ≤ gap t f 0 2) (h₂ : g ≤ gap t f 1 2) :
    risk k t ρ f {0, 1} ≤ 2 * tailFactor ρ g ^ k := by
  exact CamusCollapse.pairRisk k ρ t g f hf hr hr' ht ht' hg h₁ h₂

theorem singleRisk (k : ℕ) (ρ t g : ℝ) (f : Vector) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 ≤ g)
    (h₁ : g ≤ f 0 - f 1) (h₂ : g ≤ f 0 - f 2)
    (h₃ : g ≤ -gap t f 1 2) (h₄ : g ≤ -gap t f 2 1) :
    risk k t ρ f {0} ≤ 4 * tailFactor ρ g ^ k := by
  exact CamusCollapse.singleRisk k ρ t g f hf hr hr' ht ht' hg h₁ h₂ h₃ h₄

theorem survival {I : Type} (P : Finset I) (h : P.Nonempty) (s : I → ℝ) (c : ℝ) :
    (∃ i ∈ P, c ≤ s i) ↔ c ≤ P.sup' h s := by
  exact CamusCollapse.survival P h s c

theorem matchAccuracy (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    channel (high x) miscall ∧ (∑ i, high x i) = 17/25 ∧ correct (high x) = 107/125 := by
  exact CamusCollapse.matchAccuracy x hx hx'

theorem fullMass (x : ℝ) :
    full x = ![(1785 + 540*x)/3125, (3424 - 999*x)/12500, (1936 - 1161*x)/12500] := by
  exact CamusCollapse.fullMass x

theorem visible (v : Vector) (hv : 0 < v 1) (h₁ : v 1 < v 0) (h₂ : v 2 ≤ v 1)
    (h₃ : 0 ≤ v 2) (b : Prop) [Decidable b] (hb : b ↔ 3 * v 2 < v 1) :
    keepAlways v (outcome b) ∧ (better v (outcome b) ↔ b) := by
  exact CamusCollapse.visible v hv h₁ h₂ h₃ b hb

theorem phase (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    keepAlways (full x) (outcome (596/621 < x)) ∧
    (better (full x) (outcome (596/621 < x)) ↔ 596/621 < x) ∧
    keepAlways (high x) (outcome (x < 17/42)) ∧
    (better (high x) (outcome (x < 17/42)) ↔ x < 17/42) := by
  exact CamusCollapse.phase x hx hx'

theorem comparison (t : ℝ) (f : Vector) (i j : Label) :
    f i - f j > t * (f i + f j) ↔ 0 < gap t f i j := by
  exact CamusCollapse.comparison t f i j

theorem scaleInvariant (a t : ℝ) (f : Vector) (S : Finset Label) (ha : 0 < a) :
    allKeep t (fun i => a * f i) S ↔ allKeep t f S := by
  exact CamusCollapse.scaleInvariant a t f S ha

theorem validChannels :
    channel helpHigh helpWrong ∧ channel harmHigh harmWrong := by
  exact CamusCollapse.validChannels

theorem opposite_calibrated_examples :
    networkLaw = trueLaw ∧
    keepAlways (estimated helpHigh helpWrong) {0} ∧ keepAlways helpHigh {0, 1} ∧
    keepAlways (estimated harmHigh harmWrong) {0, 1} ∧ keepAlways harmHigh {0} := by
  exact CamusCollapse.opposite_calibrated_examples

theorem defaultRecovery (k : ℕ) (ρ : ℝ) (f : Vector)
    (hf : distribution f) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    1 - risk k (1/2) ρ f {0, 1} =
      ∑ x : Fin k → Option Label,
        if 3 * counts x 2 < counts x 0 ∧ 3 * counts x 2 < counts x 1 then
          mass ρ f x else 0 := by
  exact CamusCollapse.defaultRecovery k ρ f hf hr hr'

theorem selectedMass (x s : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (fun i => (if s ≤ 1 then high x i else 0) +
          (if s ≤ 11/20 then full x i - high x i else 0)) =
      (if s ≤ 11/20 then full x else high x) ∧
    (∀ i, high x i ≤ full x i) ∧
    (keepAlways (if s ≤ 11/20 then full x else high x) {0, 1} ↔
      (s ≤ 11/20 ∧ 596/621 < x) ∨ (11/20 < s ∧ x < 17/42)) := by
  exact CamusCollapse.selectedMass x s hx hx' hs hs'

theorem extraErrors {α : Type} [DecidableEq α] (base truth fit : Finset α) :
    ((base ∪ fit) \ (base ∪ truth)).card + ((base ∪ truth) \ (base ∪ fit)).card =
    ((fit \ base) \ (truth \ base)).card + ((truth \ base) \ (fit \ base)).card := by
  exact CamusCollapse.extraErrors base truth fit

theorem certificateSound (data : List Fit) (i : Fin 4) (best next loss : ℕ)
    (h : certified data i best next loss = true) (hlt : next < best) :
    (∃ r ∈ data, gainAt i r = best) ∧
    (∃ r ∈ data, gainAt i r = next) ∧
    (∀ r ∈ data, gainAt i r < best → gainAt i r ≤ next) ∧
    (∀ r ∈ data, gainAt i r ≤ best) ∧
    (∀ r ∈ data, (∀ s ∈ data, gainAt i s ≤ gainAt i r) →
      gainAt i r = best ∧ clusterLoss r.1 = loss) := by
  exact CamusCollapse.certificateSound data i best next loss h hlt

theorem pairedWitnesses :
    certified benchmark 0 174 164 5 = true ∧
    certified benchmark 1 126 121 0 = true ∧
    certified benchmark 2 62 55 0 = true ∧
    certified benchmark 3 143 138 5 = true := by
  exact CamusCollapse.pairedWitnesses

theorem witnessOptima (i : Fin 4) (r : Fit) (hr : r ∈ benchmark)
    (opt : ∀ s ∈ benchmark, gainAt i s ≤ gainAt i r) :
    gainAt i r = ![174, 126, 62, 143] i ∧ clusterLoss r.1 = ![5, 0, 0, 5] i := by
  exact CamusCollapse.witnessOptima i r hr opt

end CamusCollapseChallenge
