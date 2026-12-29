module

public import BlobLikelihood.TableDefs
public import BlobLikelihood.OrderDefs

@[expose] public section
namespace BlobLikelihoodChallenge
open BlobLikelihood
open scoped Classical

theorem envelope_bound {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g ≤ relaxedScore c g := by
  sorry

theorem envelope_exact_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (c : α → ℝ) (g : ι → α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    exactScore c g = relaxedScore c g ↔
      ∃ i, ∀ a, 0 < c a → g i a = envelope g a := by
  sorry

theorem universal_collapse_iff {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (g : ι → α → ℝ) :
    (∀ c : α → ℝ, (∀ a, 0 ≤ c a) → exactScore c g = relaxedScore c g) ↔
      ∃ i, ∀ a, g i a = envelope g a := by
  sorry

theorem dominance_safe {α : Type*} [Fintype α] (c f g : α → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hfg : ∀ a, f a ≤ g a) :
    contextScore c f ≤ contextScore c g := by
  sorry

theorem jc_gall_values :
    (∀ a : State, weightedGall false a = ![1225, 825, 375, 375] a / 79872) ∧
    (∀ a : State, weightedGall true a = ![1344, 784, 336, 336] a / 79872) := by
  sorry

theorem jc_gall_gap :
    mean (weightedGall false) = 175 / 19968 ∧
    mean (weightedGall true) = 175 / 19968 ∧
    mean localUpper = 973 / 106496 ∧
    mean localUpper = (417 / 400) * mean (weightedGall false) := by
  sorry

theorem mean_stem (f : Message) : mean (stem f) = mean f := by
  sorry

theorem jc_stem_factor :
    1 < amplification ∧
    (∀ s : Bool, ∀ a : State,
      amplification * stem (weightedGall s) a ≤ stem localUpper a) ∧
    amplification * stem (weightedGall true) 0 = stem localUpper 0 := by
  sorry

theorem scaffold_amplification (t : Scaffold) :
    (∀ s : Plan t, ∀ a : State,
      amplification ^ t.buds * eval t s a ≤ upper t a) ∧
    amplification ^ t.buds * best t ≤ mean (upper t) := by
  sorry

theorem scaffold_ratio (t : Scaffold) :
    0 < best t ∧ amplification ^ t.buds ≤ mean (upper t) / best t := by
  sorry

theorem arbitrary_size (n : ℕ) :
    (comb n).buds = n + 1 ∧
    amplification ^ (n + 1) * best (comb n) ≤ mean (upper (comb n)) := by
  sorry

theorem frontier_exact (t : Scaffold) (f : Message) :
    f ∈ frontier t ↔ ∃ s : Plan t, eval t s = f := by
  sorry

theorem frontier_nonempty (t : Scaffold) : (frontier t).Nonempty := by
  sorry

theorem frontier_best (t : Scaffold) (h : (frontier t).Nonempty) :
    (frontier t).sup' h mean = best t := by
  sorry

theorem stem_formula (f : Message) (a : State) :
    stem f a = f a / 2 + (f 0 + f 1 + f 2 + f 3) / 8 := by
  sorry

theorem stem_dual (c f : Message) :
    contextScore c (stem f) = contextScore (stem c) f := by
  sorry

theorem ordered_stem {f : Message} (h : Ordered f) : Ordered (stem f) := by
  sorry

theorem sharp_stem {f : Message} (h : Sharp f) : Sharp (stem f) := by
  sorry

theorem sharp_product {f g : Message} (hf : Ordered f) (hg : Sharp g) :
    Sharp (fun a => f a * g a) := by
  sorry

theorem eval_sharp (t : Scaffold) (s : Plan t) : Sharp (eval t s) := by
  sorry

theorem local_preference (c : Message) (hc : Ordered c) :
    contextScore c (weightedGall false) ≤ contextScore c (weightedGall true) ∧
    (c 1 < c 0 → contextScore c (weightedGall false) < contextScore c (weightedGall true)) := by
  sorry

theorem transfer_context (t : Scaffold) (s : Plan t) (c : Message) (hc : Ordered c) :
    contextScore c (eval t s) ≤ contextScore c (eval t (transferPlan t)) ∧
    (contextScore c (eval t s) = contextScore c (eval t (transferPlan t)) →
      s = transferPlan t ∨ (t = .bud ∧ c 0 = c 1)) := by
  sorry

theorem transfer_optimal (t : Scaffold) :
    best t = mean (eval t (transferPlan t)) ∧
    ∀ s : Plan t, mean (eval t s) = best t → t ≠ .bud → s = transferPlan t := by
  sorry

theorem prefix_iff (f g : Message) :
    PrefixLe f g ↔ ∀ c : Message, Decreasing c → contextScore c f ≤ contextScore c g := by
  sorry

theorem test_representative (S : Finset Message) (u : Message) (hu : u ∈ S)
    (h : ∀ f ∈ S, rankScore f ≤ rankScore u) :
    Represents S u ↔ ∃ v, Represents S v := by
  sorry

theorem representative_best (S : Finset Message) (u c : Message) (h : Represents S u)
    (hc : Decreasing c) :
    IsGreatest {z : ℝ | ∃ f ∈ S, contextScore c f = z} (contextScore c u) := by
  sorry

theorem combine_representatives (op : Message → Message → Message)
    (hop : PreservesOrder op) (S T : Finset Message) (u v : Message)
    (hu : Represents S u) (hv : Represents T v) :
    Represents (joinTable op S T) (op u v) := by
  sorry

theorem jc_preserves_order : PreservesOrder jcJoin := by
  sorry

end BlobLikelihoodChallenge
