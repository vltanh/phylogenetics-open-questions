module

public import Bicomb.RootLink
public import Bicomb.PdaLaw
public import Bicomb.ProductWitness

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {r v : RootArray}

theorem RootWeights.prefix (hw : RootWeights p r.w) (hp : ProbabilityLaw p)
    (hv : RootWeights q v.w) (hq : ProbabilityLaw q)
    (hpos : ∀ j, 0 < v.w 0 j) (ge : AllElimination q)
    (he : r.w 1 1 = v.w 1 1) (n : ℕ) (ht : ∀ k, k+6 ≤ n → r.test k) :
    SameThrough p q n := by
  apply RootWeights.ext hp hq hw hv n
  exact fun i j hij => RootArray.determined he hpos n ht
    (hv.tests hq (all_implies_pair ge)) (i+j) hij i j rfl

theorem root_prefix_tests (hw : RootWeights p r.w) (hp : ProbabilityLaw p)
    (n : ℕ) (hn : 7 ≤ n) (ht : ∀ k, k+6 ≤ n → r.test k) :
    SameThrough p pdaLaw n ∨ SameThrough p productLaw n := by
  rcases r.dichotomy (ht 0 (by omega)) (ht 1 (by omega)) with he|he
  · exact .inl (hw.prefix (v := uniformArray) hp uniform_weights pda_probability
      (uniform_array_pos 0) pda_elimination (he.trans uniform_four.symm) n ht)
  · exact .inr (hw.prefix (v := productArray) hp product_weights product_probability
      (product_array_pos 0) product_elimination (he.trans product_four.symm) n ht)

theorem root_prefix (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) (n : ℕ) (hn : 7 ≤ n) (ht : PairsThrough p n) :
    SameThrough p pdaLaw n ∨ SameThrough p productLaw n := by
  obtain ⟨w,hw⟩ := hr
  let r := hw.array hp hs
  have e : RootWeights p r.w := hw
  apply root_prefix_tests e hp n hn
  intro k hk
  exact e.pair_test hp (by decide) (pair_subset k) (ht _ _ (by rwa [Finset.card_range])
    (by decide) (pair_subset k)) (Finset.card_range _)

theorem root_classification (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hr : RootOnly p) :
    PairElimination p ↔ SameFamily p pdaLaw ∨ SameFamily p productLaw := by
  constructor
  · intro hg
    obtain ⟨w,hw⟩ := hr
    let r := hw.array hp hs
    have e : RootWeights p r.w := hw
    have a := e.tests hp hg
    rcases r.dichotomy (a 0) (a 1) with he|he
    · left
      intro x hx
      exact e.prefix (v := uniformArray) hp uniform_weights pda_probability
        (uniform_array_pos 0) pda_elimination (he.trans uniform_four.symm) x.card
        (fun k _ => a k) x hx le_rfl
    · right
      intro x hx
      exact e.prefix (v := productArray) hp product_weights product_probability
        (product_array_pos 0) product_elimination (he.trans product_four.symm) x.card
        (fun k _ => a k) x hx le_rfl
  · rintro (h|h)
    · exact all_implies_pair (same_all h pda_elimination)
    · exact all_implies_pair (same_all h product_elimination)

theorem root_group_iff (hp : ProbabilityLaw p) (hr : RootOnly p) :
    AllElimination p ↔ SameFamily p pdaLaw ∨ SameFamily p productLaw := by
  constructor
  · intro hg
    exact (root_classification hp (all_sampling hp hg) hr).mp (all_implies_pair hg)
  · rintro (h|h)
    · exact same_all h pda_elimination
    · exact same_all h product_elimination

end Bicomb
