module

public import BlobLikelihood.Tables

@[expose] public section
namespace BlobLikelihoodChallenge
open BlobLikelihood
open scoped Classical

theorem envelope_bound {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g ≤ relaxedScore c g := by
  exact BlobLikelihood.envelope_bound c g hc

theorem envelope_exact_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g = relaxedScore c g ↔
      ∃ i, ∀ a, 0 < c a → g i a = envelope g a := by
  exact BlobLikelihood.envelope_exact_iff c g hc

theorem universal_collapse_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (g : ι → α → ℝ) :
    (∀ c : α → ℝ, (∀ a, 0 ≤ c a) → exactScore c g = relaxedScore c g) ↔
      ∃ i, ∀ a, g i a = envelope g a := by
  exact BlobLikelihood.universal_collapse_iff g

theorem dominance_safe {α : Type*} [Fintype α] (c f g : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hfg : ∀ a, f a ≤ g a) :
    contextScore c f ≤ contextScore c g := by
  exact BlobLikelihood.dominance_safe c f g hc hfg

theorem jc_gall_values :
    (∀ a : State, weightedGall false a = ![1225, 825, 375, 375] a / 79872) ∧
    (∀ a : State, weightedGall true a = ![1344, 784, 336, 336] a / 79872) := by
  exact BlobLikelihood.jc_gall_values

theorem jc_gall_gap :
    mean (weightedGall false) = 175 / 19968 ∧
    mean (weightedGall true) = 175 / 19968 ∧
    mean localUpper = 973 / 106496 ∧
    mean localUpper = (417 / 400) * mean (weightedGall false) := by
  exact BlobLikelihood.jc_gall_gap

theorem mean_stem (f : Message) : mean (stem f) = mean f := by
  exact BlobLikelihood.mean_stem f

theorem jc_stem_factor :
    1 < amplification ∧
    (∀ s : Bool, ∀ a : State,
      amplification * stem (weightedGall s) a ≤ stem localUpper a) ∧
    amplification * stem (weightedGall true) 0 = stem localUpper 0 := by
  exact BlobLikelihood.jc_stem_factor

theorem scaffold_amplification (t : Scaffold) :
    (∀ s : Plan t, ∀ a : State,
      amplification ^ t.buds * eval t s a ≤ upper t a) ∧
    amplification ^ t.buds * best t ≤ mean (upper t) := by
  exact BlobLikelihood.scaffold_amplification t

theorem scaffold_ratio (t : Scaffold) :
    0 < best t ∧ amplification ^ t.buds ≤ mean (upper t) / best t := by
  exact BlobLikelihood.scaffold_ratio t

theorem arbitrary_size (n : ℕ) :
    (comb n).buds = n + 1 ∧
    amplification ^ (n + 1) * best (comb n) ≤ mean (upper (comb n)) := by
  exact BlobLikelihood.arbitrary_size n

theorem frontier_exact (t : Scaffold) (f : Message) :
    f ∈ frontier t ↔ ∃ s : Plan t, eval t s = f := by
  exact BlobLikelihood.frontier_exact t f

theorem frontier_nonempty (t : Scaffold) : (frontier t).Nonempty := by
  exact BlobLikelihood.frontier_nonempty t

theorem frontier_best (t : Scaffold) (h : (frontier t).Nonempty) :
    (frontier t).sup' h mean = best t := by
  exact BlobLikelihood.frontier_best t h

theorem stem_formula (f : Message) (a : State) :
    stem f a = f a / 2 + (f 0 + f 1 + f 2 + f 3) / 8 := by
  exact BlobLikelihood.stem_formula f a

theorem stem_dual (c f : Message) :
    contextScore c (stem f) = contextScore (stem c) f := by
  exact BlobLikelihood.stem_dual c f

theorem ordered_stem {f : Message} (h : Ordered f) : Ordered (stem f) := by
  exact BlobLikelihood.ordered_stem h

theorem sharp_stem {f : Message} (h : Sharp f) : Sharp (stem f) := by
  exact BlobLikelihood.sharp_stem h

theorem sharp_product {f g : Message} (hf : Ordered f) (hg : Sharp g) :
    Sharp (fun a => f a * g a) := by
  exact BlobLikelihood.sharp_product hf hg

theorem eval_sharp (t : Scaffold) (s : Plan t) : Sharp (eval t s) := by
  exact BlobLikelihood.eval_sharp t s

theorem local_preference (c : Message) (hc : Ordered c) :
    contextScore c (weightedGall false) ≤ contextScore c (weightedGall true) ∧
    (c 1 < c 0 → contextScore c (weightedGall false) < contextScore c (weightedGall true)) := by
  exact BlobLikelihood.local_preference c hc

theorem transfer_context (t : Scaffold) (s : Plan t) (c : Message) (hc : Ordered c) :
    contextScore c (eval t s) ≤ contextScore c (eval t (transferPlan t)) ∧
    (contextScore c (eval t s) = contextScore c (eval t (transferPlan t)) →
      s = transferPlan t ∨ (t = .bud ∧ c 0 = c 1)) := by
  exact BlobLikelihood.transfer_context t s c hc

theorem transfer_optimal (t : Scaffold) :
    best t = mean (eval t (transferPlan t)) ∧
    ∀ s : Plan t, mean (eval t s) = best t → t ≠ .bud → s = transferPlan t := by
  exact BlobLikelihood.transfer_optimal t

theorem prefix_iff (f g : Message) :
    PrefixLe f g ↔ ∀ c : Message, Decreasing c → contextScore c f ≤ contextScore c g := by
  exact BlobLikelihood.prefix_iff f g

theorem test_representative (S : Finset Message) (u : Message) (hu : u ∈ S)
    (h : ∀ f ∈ S, rankScore f ≤ rankScore u) :
    Represents S u ↔ ∃ v, Represents S v := by
  exact BlobLikelihood.test_representative S u hu h

theorem representative_best (S : Finset Message) (u c : Message) (h : Represents S u)
    (hc : Decreasing c) :
    IsGreatest {z : ℝ | ∃ f ∈ S, contextScore c f = z} (contextScore c u) := by
  exact BlobLikelihood.representative_best S u c h hc

theorem combine_representatives (op : Message → Message → Message)
    (hop : PreservesOrder op) (S T : Finset Message) (u v : Message)
    (hu : Represents S u) (hv : Represents T v) :
    Represents (joinTable op S T) (op u v) := by
  exact BlobLikelihood.combine_representatives op hop S T u v hu hv

theorem jc_preserves_order : PreservesOrder jcJoin := by
  exact BlobLikelihood.jc_preserves_order

end BlobLikelihoodChallenge
