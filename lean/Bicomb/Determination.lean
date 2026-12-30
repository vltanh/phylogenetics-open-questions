module

public import Bicomb.ChildClassification
public import Bicomb.MixturePrefix
public import Bicomb.Stability

@[expose] public noncomputable section
namespace Bicomb
open scoped Classical
variable {p : Law}

theorem root_determination (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) (N : ℕ) (hn : 7 ≤ N) :
    PairsThrough p N ↔ SameThrough p pdaLaw N ∨ SameThrough p productLaw N := by
  refine ⟨root_prefix hp hs hr N hn,?_⟩
  rintro (h|h)
  · exact (h.groups pda_elimination).pairs
  · exact (h.groups product_elimination).pairs

theorem bicomb_determination (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : p fiveLabels giraffe = 0)
    (N : ℕ) (hn : 7 ≤ N) :
    (∀ n, 6 ≤ n → n ≤ N → RootPairTest p (Finset.range n)) ↔
      SameThrough p combLaw N ∨ SameThrough p markedLaw N := by
  refine ⟨bicomb_prefix hp he hs ((support_iff_giraffe_zero hp he hs).mpr hg) N hn,fun h => ?_⟩
  have ht : PairsThrough p N := by
    rcases h with h|h
    · exact (h.groups comb_elimination).pairs
    · exact (h.groups marked_elimination).pairs
  intro n low high c hc
  obtain ⟨hsub,hc₂⟩ := Finset.mem_powersetCard.mp hc
  have hlt : c ⊂ Finset.range n := Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub,fun eq => by rw [eq,Finset.card_range] at hc₂; omega⟩
  exact eliminate_event (ht _ _ (by rwa [Finset.card_range]) hc₂ hlt) _

theorem markov_determination (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hm : MarkovBranching p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ SameThrough p combLaw N ∨ SameThrough p pdaLaw N ∨
      SameThrough p yuleLaw N := by
  refine ⟨markov_prefix hp he hs hm N hn,?_⟩
  rintro (h|h|h)
  · exact (h.groups comb_elimination).pairs
  · exact (h.groups pda_elimination).pairs
  · exact (h.groups yule_elimination).pairs

theorem child_tests_iff (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : CommonChildren p) (N : ℕ) (hn : 8 ≤ N) :
    PairsThrough p N ↔ GroupsThrough p N := by
  refine ⟨fun h => ?_,GroupsThrough.pairs⟩
  rcases (child_prefix hp he hs hc N hn).mp h with t|t|t|t|t
  · exact t.groups comb_elimination
  · exact t.groups marked_elimination
  · exact t.groups pda_elimination
  · exact t.groups product_elimination
  · exact t.groups yule_elimination

theorem mixture_determination {a b d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) :
    PairsThrough (mixture a b d e f) 7 ↔ a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 := by
  refine ⟨mixture_rigid ha hb hd he hf hs, fun h x c _ => ?_⟩
  exact all_implies_pair ((mixture_iff ha hb hd he hf hs).mpr h) x c

end Bicomb
