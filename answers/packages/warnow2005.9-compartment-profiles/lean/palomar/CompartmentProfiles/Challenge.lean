module
public import CompartmentProfiles.TargetDefs

@[expose] public noncomputable section

open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfiles

/-- `eliminate` Independent compartment choices can be eliminated before the common exterior assignment. -/
theorem compartment_minima {X I A : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (base : X → ℝ) (cost : X → I → A → ℝ) :
    finiteMinimum (fun p : X × (I → A) => base p.1 + ∑ i, cost p.1 i (p.2 i)) =
      finiteMinimum (fun x => base x + ∑ i, finiteMinimum (cost x i)) := by
  sorry

/-- `metric` Characterization of exact metric terminals. -/
theorem metric_placeholder_iff {A : Type} [Fintype A] [Nonempty A] [MetricSpace A]
    (cost : A → ℝ) (S : Finset A) (hS : S.Nonempty) (c : ℝ) :
    (∀ p, metricMessage cost p = c + setDistance S hS p) ↔
      c = finiteMinimum cost ∧ S = rootSet cost ∧
      ∀ r, setDistance S hS r ≤ cost r - c := by
  sorry

/-- `metric` Unit costs preserve the full set of optimal root states. -/
theorem unit_root_set_exact {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (cost : A → ℕ) (p : A) :
    finiteMinimum (fun r => cost r + unitChange p r) =
      finiteMinimum cost + (if p ∈ rootSet cost then 0 else 1) := by
  sorry

/-- `single` Any predetermined choices at the two ambiguous sites permit a strict quartet reversal. -/
theorem archetype_quartet_reversal (a b : Bool) :
    (∀ t, reversalExact a b t = (![6, 5, 6] : Fin 3 → ℕ) t) ∧
    (∀ t, reversalSingle a b t = (![4, 5, 6] : Fin 3 → ℕ) t) := by
  sorry

/-- `observe` No exterior assignment can decrease a metric envelope faster than the edit distance. -/
theorem envelope_triangle {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x y : J → A) :
    let table := fun t j => metricMessage (cost t j)
    scenario table x ≤ scenario table y + editSum x y := by
  sorry

/-- `observe` A single observed exterior sequence already realizes the value of the envelope. -/
theorem exterior_one_leaf {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + editSum x y) = scenario table x := by
  sorry

/-- `observe` Two equal observed exterior sequences realize the value at their common state. -/
theorem exterior_observes_envelope {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + 2 * editSum x y) = scenario table x := by
  sorry

/-- `relax` A topology realizes the coordinate lower bound exactly when it minimizes every term. -/
theorem coordinate_relaxation {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    (table : T → J → A → ℝ) (x : J → A) :
    (∑ j, finiteMinimum (fun t => table t j (x j))) ≤ scenario table x ∧
      (scenario table x = (∑ j, finiteMinimum (fun t => table t j (x j))) ↔
        ∃ t, ∀ j, table t j (x j) = finiteMinimum (fun u => table u j (x j))) := by
  sorry

/-- `relax` Loss from fixing an internally optimal topology is bounded by the number of sites. -/
theorem local_choice_bound {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    [DecidableEq A] (offset : T → ℕ) (roots : T → J → Finset A)
    (selected : T) (h : offset selected = minimumOffset offset) (x : J → A) :
    unitEnvelope offset roots x ≤ unitProfile (offset selected) (roots selected) x ∧
      unitProfile (offset selected) (roots selected) x ≤
        unitEnvelope offset roots x + Fintype.card J := by
  sorry

/-- `relax` Repeating one triple pattern attains one extra step per site. -/
theorem local_choice_sharp (n : ℕ) :
    let T := fun t : Fin 3 => rootedTriple (leaf 0) (leaf 1) (leaf 2) t
    let X := freeColumns 0
    (∀ t, treeScore X (T t) = 1) ∧
    (∑ _ : Fin n, unitMessage X (T 0) true) =
      finiteMinimum (fun t => ∑ _ : Fin n, unitMessage X (T t) true) + n := by
  sorry

/-- `relax` Minimizing a single site over all topologies gives one exact set-valued terminal. -/
theorem unit_coordinate {A T : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype T] [Nonempty T] (cost : T → A → ℕ) (p : A) :
    let m := fun r => finiteMinimum fun t => cost t r
    finiteMinimum (fun t => finiteMinimum fun r => cost t r + unitChange p r) =
      finiteMinimum m + (if p ∈ rootSet m then 0 else 1) := by
  sorry

/-- `boxes` Exact unit terminals require the floor projections, sufficient offsets and covering boxes. -/
theorem unit_box_criterion {A J T : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (h : ∀ t j, (roots t j).Nonempty)
    (a : ℕ) (B : J → Finset A) (hB : ∀ j, (B j).Nonempty) :
    (∀ x, unitEnvelope offset roots x = unitProfile a B x) ↔
      a = minimumOffset offset ∧ B = unionAtFloor offset roots ∧
      (∀ t, a + violations B (roots t) ≤ offset t) ∧
      (∀ x : J → A, ∃ t, offset t = a + violations B (roots t) ∧
        ∀ j, x j ∈ minimumBox B (roots t) j) := by
  sorry

/-- `boxes` With equal internal costs, covering the coordinate product is necessary and sufficient. -/
theorem common_offset_terminal {A J T : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype J] [Fintype T] [Nonempty T] (c : ℕ) (S : T → J → Finset A) (h : ∀ t j, (S t j).Nonempty) :
    let B := fun j => univ.biUnion (fun t => S t j)
    (∀ x, unitEnvelope (fun _ => c) S x = unitProfile c B x) ↔
      (∀ x : J → A, (∀ j, x j ∈ B j) → ∃ t, ∀ j, x j ∈ S t j) := by
  sorry

/-- `two` Simultaneous topology choice produces a binary profile without an additive representation. -/
theorem smallest_binary_coupling :
    freeTripleProfile false false = 2 ∧ freeTripleProfile false true = 2 ∧
      freeTripleProfile true false = 2 ∧ freeTripleProfile true true = 3 ∧
      ¬ ∃ (a : ℝ) (f g : Bool → ℝ),
        ∀ x y, (freeTripleProfile x y : ℝ) = a + f x + g y := by
  sorry

/-- `many` Every binary exterior word has an explicit score for each represented topology. -/
theorem external_profile {k : ℕ} (hk : 0 < k) (a : Association k) (x : ExternalWord k) :
    externalProfile a x = blockFloor k + ∑ i, wordPenalty a x i := by
  sorry

/-- `many` A designated exterior word penalizes exactly the blocks with the wrong resolution. -/
theorem private_block_scores {k : ℕ} (hk : 0 < k)
    (association desired : Fin k → Fin 3) :
    blockProfile association desired = blockFloor k +
      (Finset.univ.filter fun j => association j ≠ desired j).card := by
  sorry

/-- `many` Every one of the legal topologies is necessary in an exact retained list. -/
theorem explicit_profile_list_requires_every_topology {k : ℕ} (hk : 0 < k)
    (kept : Finset (Fin k → Fin 3)) (hkept : kept.Nonempty)
    (h : ∀ desired, kept.inf' hkept (fun association => blockProfile association desired) =
      blockFloor k) :
    kept = Finset.univ ∧ kept.card = 3 ^ k := by
  sorry

/-- `many` The exact envelope factors into the excess number of ones in each block. -/
theorem block_factorization {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    blockEnvelope x = blockFloor k + ∑ i : Fin k, excess (fun j => x (i,j)) := by
  sorry

/-- `obstruction` The join and meet of the designated words expose their Hamming distance. -/
theorem crossing_values {k : ℕ} (hk : 0 < k) (a b : Association k) :
    blockEnvelope (indicatorWord a) = blockFloor k ∧
    blockEnvelope (commonWord a b) = blockFloor k ∧
    blockEnvelope (joinedWord a b) = blockFloor k + dissimilarity a b := by
  sorry

/-- `obstruction` Any additive profile tight at both designated words forces nearby associations. -/
theorem additive_diameter {k : ℕ} (hk : 0 < k) (c : ℝ) (u : BlockSite k → Bool → ℝ)
    (a b : Association k) (ε : ℝ)
    (h : ∀ x, (blockEnvelope x:ℝ) - ε ≤ addClause c u x)
    (ha : addClause c u (indicatorWord a) ≤ blockFloor k + ε)
    (hb : addClause c u (indicatorWord b) ≤ blockFloor k + ε) :
    (dissimilarity a b:ℝ) ≤ 4*ε := by
  sorry

/-- `obstruction` Uniform error below one quarter requires at least three profiles per block multiplicatively. -/
theorem additive_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ) (he : ε < 1/4)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    3^k ≤ Fintype.card L := by
  sorry

/-- `obstruction` A weighted count bounds the size of approximate additive representations. -/
theorem approximate_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε)
    (z : ℝ) (hz : 1 ≤ z) :
    (3:ℝ)^k * z^(k-⌊4*ε⌋₊) ≤ Fintype.card L * (z+2)^k := by
  sorry

/-- `obstruction` The represented topologies give an exact additive list of size three to the power k. -/
theorem additive_list_upper {k : ℕ} (hk : 0 < k) :
    Fintype.card (Association k) = 3^k ∧
    ∀ x : ExternalWord k, additiveEnvelope (fun _ => blockFloor k) representedCosts x =
      (blockEnvelope x:ℝ) := by
  sorry

/-- `anchor` Optimizing the common neighbor of repeated exterior leaves preserves additive list size. -/
theorem anchored_envelope {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (c : L → ℝ)
    (u : L → BlockSite k → Bool → ℝ) (x : ExternalWord k) :
    anchored (additiveEnvelope c u) x =
      additiveEnvelope c (fun l => effectiveTable (u l)) x := by
  sorry

/-- `anchor` Two equal ordinary leaves realize each true binary score. -/
theorem anchor_recovery {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    anchored (fun y => (blockEnvelope y:ℝ)) x = blockEnvelope x := by
  sorry

/-- `anchor` Approximation on actual two-leaf exteriors already forces the full exact list at small error. -/
theorem anchored_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ) (he : ε < 1/4)
    (h : ∀ x, |anchored (additiveEnvelope c u) x -
      anchored (fun y => (blockEnvelope y:ℝ)) x| ≤ ε) :
    3^k ≤ Fintype.card L := by
  sorry

/-- `uniform` Every single additive profile has worst absolute error at least k over three. -/
theorem single_profile_lower {k : ℕ} (hk : 0 < k) (c : ℝ)
    (u : BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |addClause c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    (k:ℝ)/3 ≤ ε := by
  sorry

/-- `uniform` Slope two thirds and a common offset attain the minimax error. -/
theorem single_profile_upper {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    |addClause ((blockFloor k:ℝ) - k/3) (slopeTable k) x - (blockEnvelope x:ℝ)| ≤ (k:ℝ)/3 := by
  sorry

/-- `overlap` Every overlapping subproblem prefers a quartet different from the full optimum. -/
theorem overlapping_quartets :
    (∀ t, referenceScores univ t = (![6,8,8] : Fin 3 → ℕ) t) ∧
    (∀ i t, referenceScores {i} t = (![4,3,4] : Fin 3 → ℕ) t) := by
  sorry

/-- `fold` The permitted states and offset encode the entire binary message. -/
theorem fitch_message {X : Type} (col : X → Bool) (t : CompartmentProfiles.Tree X) (p : Bool) :
    maskCost (fitchFold (binaryTip ∘ col) t) p = unitMessage col t p := by
  sorry

/-- `fold` Reusing group summaries preserves the total score on every binary backbone. -/
theorem backbone_score {X I J : Type} [Fintype J] (cols : J → X → Bool)
    (groups : I → CompartmentProfiles.Tree X) (t : CompartmentProfiles.Tree I) :
    (∑ j, treeScore (cols j) (graft groups t)) =
      ∑ j, (fitchFold (fun i => fitchFold (binaryTip ∘ cols j) (groups i)) t).2 := by
  sorry

end CompartmentProfiles
