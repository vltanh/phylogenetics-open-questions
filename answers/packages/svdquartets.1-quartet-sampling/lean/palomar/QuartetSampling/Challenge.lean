import Mathlib

-- Independent definitions, copied mechanically from the library.
namespace QuartetSampling
open Finset

abbrev Taxon (k : ℕ) := Fin k × Fin 3

def triple {k : ℕ} (i : Fin k) : Finset (Taxon k) :=
  Finset.univ.map ⟨fun j => (i,j), fun _ _ h => (Prod.mk.inj h).2⟩

def quartets (k : ℕ) : Finset (Finset (Taxon k)) := Finset.univ.powersetCard 4

def witnesses {k : ℕ} (i : Fin k) : Finset (Finset (Taxon k)) :=
  (quartets k).filter (triple i ⊆ ·)

abbrev Configuration (k : ℕ) := Fin k → Fin 3

def Separates {α : Type*} [DecidableEq α] (s : Finset α) (a b c d : α) : Prop :=
  (a ∈ s ∧ b ∈ s ∧ c ∉ s ∧ d ∉ s) ∨
  (c ∈ s ∧ d ∈ s ∧ a ∉ s ∧ b ∉ s)

def cherry {k : ℕ} (cfg : Configuration k) (i : Fin k) : Finset (Taxon k) :=
  (triple i).erase (i, cfg i)

def backbone (k : ℕ) : Finset (Finset (Taxon k)) :=
  (Finset.univ.image fun i : Fin k => triple i) ∪
  (Finset.univ.image fun i : Fin k => Finset.univ.filter fun x : Taxon k => x.1 ≤ i)

def clades {k : ℕ} (cfg : Configuration k) : Finset (Finset (Taxon k)) :=
  backbone k ∪ Finset.univ.image (cherry cfg)

def Displays {k : ℕ} (cfg : Configuration k) (a b c d : Taxon k) : Prop :=
  ∃ s ∈ clades cfg, Separates s a b c d

def Observation {k : ℕ} (cfg : Configuration k) (q : Finset (Taxon k)) :
    Taxon k → Taxon k → Taxon k → Taxon k → Prop :=
  fun a b c d => a ∈ q ∧ b ∈ q ∧ c ∈ q ∧ d ∈ q ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Displays cfg a b c d

def expect {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

def ProbabilityWeights {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

def Decoder {I D : Type*} [Fintype I] [DecidableEq I] (dec : D → (I → Fin 3) → ℝ) : Prop :=
  (∀ d cfg, 0 ≤ dec d cfg) ∧ (∀ d, ∑ cfg, dec d cfg ≤ 1)

noncomputable def conditionalError {I D : Type*} [Fintype I] [DecidableEq I]
    (obs : (I → Fin 3) → D) (dec : D → (I → Fin 3) → ℝ) : ℝ :=
  1 - (∑ cfg, dec (obs cfg) cfg) / (Fintype.card (I → Fin 3) : ℝ)

noncomputable def sampleWeight {Q : Type*} [Fintype Q] (m : ℕ) (_s : Fin m → Q) : ℝ :=
  (1 / (Fintype.card Q : ℝ)) ^ m

noncomputable def missing {Q : Type*} [DecidableEq Q] {m : ℕ}
    (W : Finset Q) (s : Fin m → Q) : ℝ :=
  if ∀ t, s t ∉ W then 1 else 0

noncomputable def missingCount {I Q : Type*} [Fintype I] [DecidableEq Q]
    {m : ℕ} (W : I → Finset Q) (s : Fin m → Q) : ℝ := ∑ i, missing (W i) s

def BinaryHierarchy {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) : Prop :=
  univ ∈ H ∧ (∀ x, {x} ∈ H) ∧ (∀ S ∈ H, S.Nonempty) ∧
  (∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
  (∀ S ∈ H, 2 ≤ S.card → ∃ A ∈ H, ∃ B ∈ H,
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S)

def prefixClade {k : ℕ} (i : Fin k) : Finset (Taxon k) :=
  univ.filter (fun x => x.1 ≤ i)

def hierarchy {k : ℕ} (cfg : Configuration k) : Finset (Finset (Taxon k)) :=
  clades cfg ∪ univ.image (fun x : Taxon k => ({x} : Finset (Taxon k)))

def LocalClade {k : ℕ} (cfg : Configuration k) (i : Fin k)
    (S : Finset (Taxon k)) : Prop :=
  S = triple i ∨ S = cherry cfg i ∨ ∃ j : Fin 3, S = {(i,j)}

abbrev Query (k : ℕ) := {q : Finset (Taxon k) // q ∈ quartets k}

def queryWitness {k : ℕ} (i : Fin k) : Finset (Query k) :=
  Finset.univ.filter (fun q => triple i ⊆ q.val)

abbrev SampleData (k m : ℕ) :=
  Fin m → Taxon k → Taxon k → Taxon k → Taxon k → Prop

def sampleObservation {k m : ℕ} (s : Fin m → Query k) (cfg : Configuration k) :
    SampleData k m := fun t => Observation cfg (s t).val

noncomputable def averageError {k m : ℕ}
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ) : ℝ :=
  expect (sampleWeight (Q := Query k) m)
    (fun s => conditionalError (sampleObservation s) (dec s))

noncomputable def fixedError {k m : ℕ}
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (cfg : Configuration k) : ℝ :=
  expect (sampleWeight (Q := Query k) m)
    (fun s => 1 - dec s (sampleObservation s cfg) cfg)

end QuartetSampling

namespace QuartetSamplingChallenge
open QuartetSampling

theorem gadget_binary_hierarchy {k : ℕ} (hk : 1 ≤ k) (cfg : Configuration k) :
    BinaryHierarchy (hierarchy cfg) := by
  sorry

theorem all_quartets_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun cfg : Configuration k =>
      fun q : Query k => Observation cfg q.val) := by
  sorry

theorem quartet_sampling_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let μ : ℝ := (k : ℝ) * (1-p)^m
    (2:ℝ)/3 * μ/(1+μ) ≤ averageError dec := by
  sorry

theorem fixed_target_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let μ : ℝ := (k : ℝ) * (1-p)^m
    ∃ cfg : Configuration k, (2:ℝ)/3 * μ/(1+μ) ≤ fixedError dec cfg := by
  sorry

theorem necessary_quartet_budget {k m : ℕ} (hk : 2 ≤ k) (δ : ℝ)
    (hδ : δ < (2:ℝ)/3)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) (hsuccess : averageError dec ≤ δ) :
    (k : ℝ) * (1 - ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ))^m ≤
      3*δ/(2-3*δ) := by
  sorry

theorem necessary_logarithmic_budget {k m : ℕ} (hk : 2 ≤ k)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < (2:ℝ)/3)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) (hsuccess : averageError dec ≤ δ) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let C : ℝ := 3*δ/(2-3*δ)
    Real.log ((k:ℝ)/C) / (-Real.log (1-p)) ≤ (m:ℝ) ∧
    Real.log ((k:ℝ)/C) / (2*p) ≤ (m:ℝ) := by
  sorry

end QuartetSamplingChallenge
