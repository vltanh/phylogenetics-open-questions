module
public import ParsimonyMatching.Certificate
public import ParsimonyMatching.Threshold

@[expose] public noncomputable section

open ParsimonyMatching Finset Classical

namespace ParsimonyMatchingResult

/-- `prop:changes` A nontrivial binary character costs one change exactly when displayed. -/
theorem length_one_iff {X : Type} [Fintype X] [DecidableEq X]
    (full : Finset (Finset X)) (s : Finset X) (hs : nontrivial s) :
    binaryLength full s = 1 ↔ displays full s := by
  exact ParsimonyMatchingProof.length_one_iff full s hs

/-- `prop:changes` The minimum in the binary change model gives the cherry savings formula. -/
theorem binary_score_eq {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges full : Finset (Finset X))
    (hx : 5 ≤ Fintype.card X) (hedge : ∀ p ∈ edges, p.card = 2) :
    binaryScore weight edges full = doubletonCost weight edges full := by
  exact ParsimonyMatchingProof.binary_score_eq weight edges full hx hedge

/-- `lem:binary` Compatible nontrivial splits extend to a binary split system. -/
theorem binary_completion {X : Type} [Fintype X] [DecidableEq X]
    (f : Finset (Finset X)) (hx : 3 ≤ Fintype.card X)
    (hc : compatibleFamily f) (hs : ∀ s ∈ f, nontrivial s) :
    ∃ g, binarySystem g ∧ «extends» f g := by
  exact ParsimonyMatchingProof.binary_completion f hx hc hs

/-- `lem:binary` A binary system displays any compatible nontrivial split. -/
theorem binary_maximal {X : Type} [Fintype X] [DecidableEq X]
    {s : Finset X} {f : Finset (Finset X)}
    (r : X) (hx : 3 ≤ Fintype.card X) (hf : binarySystem f)
    (hs : nontrivial s) (hc : ∀ t ∈ f, compatible s t) : displays f s := by
  exact ParsimonyMatchingProof.binary_maximal r hx hf hs hc

/-- `lem:lift` Projection criterion for simultaneous realization. -/
theorem split_lift {X : Type} [Fintype X] [DecidableEq X]
    (required : Finset (Finset X)) (y : Finset X)
    («partial» : Finset (Finset ↥y)) (hy : 3 ≤ y.card)
    (hp : binarySystem «partial») (hc : compatibleFamily required)
    (hs : ∀ s ∈ required, nontrivial s) :
    (∃ full, feasible required y «partial» full) ↔
      (∀ s ∈ required, projectionValid y «partial» s) := by
  exact ParsimonyMatchingProof.split_lift required y «partial» hy hp hc hs

/-- `thm:matching` Every allowed matching lifts to a common feasible extension. -/
theorem matching_extension {X : Type} [Fintype X] [DecidableEq X]
    (edges required m : Finset (Finset X)) (y : Finset X)
    (p : Finset (Finset ↥y)) (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hf : ∃ full, feasible required y p full)
    (ha : m ⊆ allowed edges required y p) (hm : isMatching m) :
    ∃ full, feasible required y p full ∧ ∀ s ∈ m, displays full s := by
  exact ParsimonyMatchingProof.matching_extension edges required m y p hx hy hf ha hm

/-- `thm:matching` A maximizing matching realizes the constrained doubleton minimum. -/
theorem exact_matching_bound {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ)
    (edges required : Finset (Finset X))
    (y : Finset X) («partial» : Finset (Finset ↥y))
    (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hedge : ∀ p ∈ edges, p.card = 2 ∧ 0 < weight p)
    (hfeasible : ∃ full, feasible required y «partial» full) :
    ∃ matching full,
      matching ⊆ allowed edges required y «partial» ∧ isMatching matching ∧
      (∀ m, m ⊆ allowed edges required y «partial» → isMatching m →
        weightOf weight m ≤ weightOf weight matching) ∧
      feasible required y «partial» full ∧
      (∀ p ∈ matching, displays full p) ∧
      doubletonCost weight edges full = 2 * weightOf weight edges - weightOf weight matching ∧
      ∀ candidate, feasible required y «partial» candidate →
        doubletonCost weight edges full ≤ doubletonCost weight edges candidate := by
  exact ParsimonyMatchingProof.exact_matching_bound weight edges required y «partial» hx hy hedge hfeasible

/-- `thm:matching` The constrained optimum in the binary change model. -/
theorem binary_matching_optimum {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges required : Finset (Finset X))
    (y : Finset X) (p : Finset (Finset ↥y))
    (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hedge : ∀ u ∈ edges, u.card = 2 ∧ 0 < weight u)
    (hf : ∃ full, feasible required y p full) :
    ∃ m full, m ⊆ allowed edges required y p ∧ isMatching m ∧
      (∀ m', m' ⊆ allowed edges required y p → isMatching m' →
        weightOf weight m' ≤ weightOf weight m) ∧
      feasible required y p full ∧
      binaryScore weight edges full = 2 * weightOf weight edges - weightOf weight m ∧
      ∀ g, feasible required y p g → binaryScore weight edges full ≤ binaryScore weight edges g := by
  exact ParsimonyMatchingProof.binary_matching_optimum weight edges required y p hx hy hedge hf

/-- `eq:mixed` Residual site certificates combine with any upper bound on cherry savings. -/
theorem mixed_score_bound {Site : Type} [DecidableEq Site]
    (sites : Finset Site) (score lower weight : Site → ℚ)
    (doubletons savings feasibleSaving : ℚ)
    (hw : ∀ j ∈ sites, 0 ≤ weight j)
    (hl : ∀ j ∈ sites, lower j ≤ score j)
    (hm : feasibleSaving ≤ savings) :
    2 * doubletons - savings + ∑ j ∈ sites, weight j * lower j ≤
      2 * doubletons - feasibleSaving + ∑ j ∈ sites, weight j * score j := by
  exact ParsimonyMatchingProof.mixed_score_bound sites score lower weight doubletons savings feasibleSaving hw hl hm

/-- `eq:dual` Rational vertex and odd-set weights cover each matching. -/
theorem dual_upper_bound {X : Type} [Fintype X] [DecidableEq X]
    (matching oddSets : Finset (Finset X))
    (weight : Finset X → ℚ) (y : X → ℚ) (z : Finset X → ℚ)
    (hm : isMatching matching) (hy : ∀ x, 0 ≤ y x)
    (hz : ∀ b ∈ oddSets, 0 ≤ z b) (ho : ∀ b ∈ oddSets, Odd b.card)
    (hcover : ∀ p ∈ matching,
      weight p ≤ (∑ x ∈ p, y x) + ∑ b ∈ oddSets, if p ⊆ b then z b else 0) :
    weightOf weight matching ≤ matchingDualCost y oddSets z := by
  exact ParsimonyMatchingProof.dual_upper_bound matching oddSets weight y z hm hy hz ho hcover

/-- `prop:force` A penalty exceeding the incumbent margin forces a split. -/
theorem incumbent_forces_split (U L weight score : ℚ) (displayed : Prop)
    (hscore : score ≤ U) (hforce : U < L + weight)
    (hpenalty : ¬ displayed → L + weight ≤ score) :
    displayed := by
  exact ParsimonyMatchingProof.incumbent_forces_split U L weight score displayed hscore hforce hpenalty

/-- `prop:force` The incumbent margin forces a nontrivial residual site to cost one change. -/
theorem binary_incumbent {X : Type} [Fintype X] [DecidableEq X]
    (f : Finset (Finset X)) (s : Finset X) (U L w other : ℚ)
    (hs : nontrivial s) (hw : 0 ≤ w) (hl : L ≤ other + w)
    (hu : other + w * binaryLength f s ≤ U) (hforce : U < L + w) :
    displays f s := by
  exact ParsimonyMatchingProof.binary_incumbent f s U L w other hs hw hl hu hforce

/-- `thm:payments` Matching duals jointly certify residual charges and the discounted savings. -/
theorem mixed_dual_certificate {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges residual required : Finset (Finset X))
    (y : Finset X) (p : Finset (Finset ↥y)) (hx : 5 ≤ Fintype.card X)
    (hedge : ∀ a ∈ edges, a.card = 2)
    (hw : ∀ s ∈ residual, 0 ≤ weight s ∧ nontrivial s)
    (charge : Finset X → Finset X → ℚ)
    (hn : ∀ s ∈ residual, ∀ a ∈ allowed edges required y p, compatible s a → charge s a = 0)
    (hbudget : ∀ s ∈ residual, ∃ price odds fee,
      covers (allowed edges required y p) (charge s) price odds fee ∧
        matchingDualCost price odds fee ≤ weight s)
    (price : X → ℚ) (odds : Finset (Finset X)) (fee : Finset X → ℚ)
    (hcover : covers (allowed edges required y p)
      (discounted weight residual charge) price odds fee)
    (full : Finset (Finset X)) (hf : feasible required y p full) :
    2 * weightOf weight edges + weightOf weight residual - matchingDualCost price odds fee ≤
      binaryScore weight edges full + binaryScore weight residual full := by
  exact ParsimonyMatchingProof.mixed_dual_certificate weight edges residual required y p hx hedge hw charge hn hbudget price odds fee hcover full hf

/-- `prop:block` A residual split priced at the matching bound suffices for exactness. -/
theorem block_exact {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges : Finset (Finset X)) (s : Finset X)
    (hx : 5 ≤ Fintype.card X) (hedge : ∀ p ∈ edges, p.card = 2)
    (hw : 0 ≤ weight s) (hs : nontrivial s)
    (hcross : ∀ p ∈ edges, ¬compatible s p)
    (price : X → ℚ) (odds : Finset (Finset X)) (fee : Finset X → ℚ)
    (hcover : covers edges weight price odds fee)
    (hcost : matchingDualCost price odds fee ≤ weight s) :
    (∀ full, binarySystem full →
      2 * weightOf weight edges + weight s ≤
        binaryScore weight edges full + binaryScore weight {s} full) ∧
    ∃ full, binarySystem full ∧ displays full s ∧
      binaryScore weight edges full + binaryScore weight {s} full =
        2 * weightOf weight edges + weight s := by
  exact ParsimonyMatchingProof.block_exact weight edges s hx hedge hw hs hcross price odds fee hcover hcost

/-- `prop:crossing` Each incompatible cherry consumes a pendant change. Equality needs an entire side. -/
theorem crossing_changes {X : Type} [Fintype X] [DecidableEq X]
    (f m : Finset (Finset X)) (s : Finset X)
    (hf : binarySystem f) (hm : isMatching m)
    (hd : ∀ p ∈ m, displays f p) (hc : ∀ p ∈ m, ¬ compatible s p) :
    m.card ≤ binaryLength f s ∧
    (m.card < min s.card (opposite s).card → m.card < binaryLength f s) := by
  exact ParsimonyMatchingProof.crossing_changes f m s hf hm hd hc

/-- `lem:cherries` Each side of any internal edge contains a cherry. -/
theorem two_cherries {X : Type} [Fintype X] [DecidableEq X]
    (hx : 5 ≤ Fintype.card X) (f edges : Finset (Finset X))
    (hf : binarySystem f) (hall : ∀ p : Finset X, p.card = 2 → p ∈ edges) :
    2 ≤ (edges.filter (displays f)).card := by
  exact ParsimonyMatchingProof.two_cherries hx f edges hf hall

/-- `thm:discount` Uniform crossing credit and a price shift for unavoidable cherries. -/
theorem crossing_certificate {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges residual required : Finset (Finset X))
    (y : Finset X) (p : Finset (Finset ↥y)) (hx : 5 ≤ Fintype.card X)
    (hedge : ∀ a ∈ edges, a.card = 2)
    (hw : ∀ s ∈ residual, 0 ≤ weight s ∧ nontrivial s)
    (charge : Finset X → Finset X → ℚ)
    (hz : ∀ s ∈ residual, ∀ a ∈ allowed edges required y p, compatible s a → charge s a = 0)
    (ha : ∀ s ∈ residual, ∀ a ∈ allowed edges required y p, ¬ compatible s a →
      charge s a ≤ weight s * (1 - 1 / (min s.card (opposite s).card : ℕ)))
    (z : ℚ) (hpos : 0 ≤ z) (hall : z ≠ 0 → ∀ a : Finset X, a.card = 2 → a ∈ edges)
    (price : X → ℚ) (odds : Finset (Finset X)) (fee : Finset X → ℚ)
    (hcover : covers (allowed edges required y p)
      (fun a => discounted weight residual charge a + z) price odds fee)
    (full : Finset (Finset X)) (hf : feasible required y p full) :
    2 * weightOf weight edges + weightOf weight residual + 2 * z -
        matchingDualCost price odds fee ≤
      binaryScore weight edges full + binaryScore weight residual full := by
  exact ParsimonyMatchingProof.crossing_certificate weight edges residual required y p hx hedge hw charge hz ha z hpos hall price odds fee hcover full hf

/-- `thm:threshold` Disjoint unit pairs saturating a smaller side give an exact two-regime formula. -/
theorem crossing_block_optimum {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges : Finset (Finset X)) (s : Finset X)
    (hx : 5 ≤ Fintype.card X) (hm : isMatching edges)
    (hunit : ∀ p ∈ edges, weight p = 1) (hw : 0 ≤ weight s) (hs : nontrivial s)
    (hsat : edges.card = s.card) (hside : s.card ≤ (opposite s).card)
    (hcross : ∀ p ∈ edges, ¬compatible s p) :
    let opt := min (2 * (edges.card : ℚ) + weight s) (edges.card + weight s * edges.card)
    (∀ f, binarySystem f → opt ≤ binaryScore weight edges f + binaryScore weight {s} f) ∧
    ∃ f, binarySystem f ∧ binaryScore weight edges f + binaryScore weight {s} f = opt := by
  exact ParsimonyMatchingProof.crossing_block_optimum weight edges s hx hm hunit hw hs hsat hside hcross

/-- `prop:recode` Every changed edge changes its endpoint state indicators. -/
theorem indicator_edge_identity {State : Type} [Fintype State] [DecidableEq State]
    (a b : State) :
    (∑ x : State, (if (a = x ↔ b = x) then (0 : ℚ) else 1)) =
      if a = b then 0 else 2 := by
  exact ParsimonyMatchingProof.indicator_edge_identity a b

/-- `prop:recode` Independent indicator minima lower-bound the original score. -/
theorem indicator_score_bound {State : Type} [Fintype State]
    (original : ℚ) (binaryOpt induced : State → ℚ)
    (hmin : ∀ a, binaryOpt a ≤ induced a) (hcost : (∑ a, induced a) = 2 * original) :
    (∑ a, binaryOpt a) / 2 ≤ original := by
  exact ParsimonyMatchingProof.indicator_score_bound original binaryOpt induced hmin hcost

/-- `prop:recode` Summing indicator minima from the edge changes of a multistate assignment. -/
theorem recoding_edges {X : Type} [Fintype X] [DecidableEq X]
    {State : Type} [Fintype State] [DecidableEq State]
    (full : Finset (Finset X)) (leaf : X → State) (left right : Finset X → State)
    (hreal : ∀ a, changeRealizes full (univ.filter fun x => leaf x = a)
      ((edgeSet full).filter fun e => ¬(left e = a ↔ right e = a))) :
    (∑ a : State, (binaryLength full (univ.filter fun x => leaf x = a) : ℚ)) / 2 ≤
      ∑ e ∈ edgeSet full, if left e = right e then (0 : ℚ) else 1 := by
  exact ParsimonyMatchingProof.recoding_edges full leaf left right hreal

/-- `prop:cuts` Arbitrary nonnegative cut charges can be certified edgewise. -/
theorem recoding_cuts {State Cut Edge : Type} [DecidableEq State]
    (edges : Finset Edge) (cuts : Finset Cut) (left right : Edge → State)
    (encode : Cut → State → Bool) (cost lower : Cut → ℚ) (weight : ℚ)
    (hn : ∀ c ∈ cuts, 0 ≤ cost c)
    (hp : ∀ a b : State, a ≠ b →
      (∑ c ∈ cuts, if encode c a = encode c b then 0 else cost c) ≤ weight)
    (hl : ∀ c ∈ cuts, lower c ≤
      ∑ e ∈ edges, if encode c (left e) = encode c (right e) then (0:ℚ) else 1) :
    (∑ c ∈ cuts, cost c * lower c) ≤
      weight * ∑ e ∈ edges, if left e = right e then (0 : ℚ) else 1 := by
  exact ParsimonyMatchingProof.recoding_cuts edges cuts left right encode cost lower weight hn hp hl

/-- `thm:panel` Fractional packing bound for star-shaped site conflicts. -/
theorem fractional_panel_upper {X : Type} [Fintype X] [DecidableEq X]
    (panels : Finset (Finset X))
    (k : ℕ) (weight : Finset X → ℚ) (hk : 1 ≤ k)
    (hs : ∀ p ∈ panels, 1 ≤ p.card ∧ p.card ≤ k)
    (hw : ∀ p ∈ panels, 0 ≤ weight p)
    (hc : ∀ x : X, (∑ p ∈ panels, if x ∈ p then weight p else 0) ≤ 1) :
    (Fintype.card X : ℚ) + ∑ p ∈ panels, weight p * ((p.card : ℚ) - 1) ≤
      2 * (Fintype.card X : ℚ) - (Fintype.card X : ℚ) / k := by
  exact ParsimonyMatchingProof.fractional_panel_upper panels k weight hk hs hw hc

/-- `thm:panel` Uniform weights on all panels of the prescribed size attain the bound. -/
theorem fractional_panel_attainment {X : Type} [Fintype X] [DecidableEq X]
    (k : ℕ) (hk : 1 ≤ k)
    (hn : k ≤ Fintype.card X) :
    let panels := (Finset.univ : Finset X).powersetCard k
    let weight : ℚ := 1 / (Nat.choose (Fintype.card X - 1) (k - 1) : ℚ)
    (∀ x : X, (∑ p ∈ panels, if x ∈ p then weight else 0) ≤ 1) ∧
      (Fintype.card X : ℚ) + ∑ p ∈ panels, weight * ((p.card : ℚ) - 1) =
        2 * (Fintype.card X : ℚ) - (Fintype.card X : ℚ) / k := by
  exact ParsimonyMatchingProof.fractional_panel_attainment k hk hn

end ParsimonyMatchingResult
