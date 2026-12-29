module
public import CompartmentProfiles.Coordinates
public import CompartmentProfiles.Anchor
public import CompartmentProfiles.Reference
public import CompartmentProfiles.Fitch

@[expose] public noncomputable section

open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesResult

/-- `eliminate` Independent compartment choices can be eliminated before the common exterior assignment. -/
theorem compartment_minima {X I A : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (base : X → ℝ) (cost : X → I → A → ℝ) :
    finiteMinimum (fun p : X × (I → A) => base p.1 + ∑ i, cost p.1 i (p.2 i)) =
      finiteMinimum (fun x => base x + ∑ i, finiteMinimum (cost x i)) := by
  exact CompartmentProfilesProof.compartment_minima base cost

/-- `metric` Characterization of exact metric terminals. -/
theorem metric_placeholder_iff {A : Type} [Fintype A] [Nonempty A] [MetricSpace A]
    (cost : A → ℝ) (S : Finset A) (hS : S.Nonempty) (c : ℝ) :
    (∀ p, metricMessage cost p = c + setDistance S hS p) ↔
      c = finiteMinimum cost ∧ S = rootSet cost ∧
      ∀ r, setDistance S hS r ≤ cost r - c := by
  exact CompartmentProfilesProof.metric_placeholder_iff cost S hS c

/-- `metric` Unit costs preserve the full set of optimal root states. -/
theorem unit_root_set_exact {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (cost : A → ℕ) (p : A) :
    finiteMinimum (fun r => cost r + unitChange p r) =
      finiteMinimum cost + (if p ∈ rootSet cost then 0 else 1) := by
  exact CompartmentProfilesProof.unit_root_set_exact cost p

/-- `single` Any predetermined choices at the two ambiguous sites permit a strict quartet reversal. -/
theorem archetype_quartet_reversal (a b : Bool) :
    (∀ t, reversalExact a b t = (![6, 5, 6] : Fin 3 → ℕ) t) ∧
    (∀ t, reversalSingle a b t = (![4, 5, 6] : Fin 3 → ℕ) t) := by
  exact CompartmentProfilesProof.archetype_quartet_reversal a b

/-- `observe` No exterior assignment can decrease a metric envelope faster than the edit distance. -/
theorem envelope_triangle {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x y : J → A) :
    let table := fun t j => metricMessage (cost t j)
    scenario table x ≤ scenario table y + editSum x y := by
  exact CompartmentProfilesProof.envelope_triangle cost x y

/-- `observe` A single observed exterior sequence already realizes the value of the envelope. -/
theorem exterior_one_leaf {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + editSum x y) = scenario table x := by
  exact CompartmentProfilesProof.exterior_one_leaf cost x

/-- `observe` Two equal observed exterior sequences realize the value at their common state. -/
theorem exterior_observes_envelope {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + 2 * editSum x y) = scenario table x := by
  exact CompartmentProfilesProof.exterior_observes_envelope cost x

/-- `relax` A topology realizes the coordinate lower bound exactly when it minimizes every term. -/
theorem coordinate_relaxation {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    (table : T → J → A → ℝ) (x : J → A) :
    (∑ j, finiteMinimum (fun t => table t j (x j))) ≤ scenario table x ∧
      (scenario table x = (∑ j, finiteMinimum (fun t => table t j (x j))) ↔
        ∃ t, ∀ j, table t j (x j) = finiteMinimum (fun u => table u j (x j))) := by
  exact CompartmentProfilesProof.coordinate_relaxation table x

/-- `relax` Loss from fixing an internally optimal topology is bounded by the number of sites. -/
theorem local_choice_bound {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    [DecidableEq A] (offset : T → ℕ) (roots : T → J → Finset A)
    (selected : T) (h : offset selected = minimumOffset offset) (x : J → A) :
    unitEnvelope offset roots x ≤ unitProfile (offset selected) (roots selected) x ∧
      unitProfile (offset selected) (roots selected) x ≤
        unitEnvelope offset roots x + Fintype.card J := by
  exact CompartmentProfilesProof.local_choice_bound offset roots selected h x

/-- `relax` Repeating one triple pattern attains one extra step per site. -/
theorem local_choice_sharp (n : ℕ) :
    let T := fun t : Fin 3 => rootedTriple (leaf 0) (leaf 1) (leaf 2) t
    let X := freeColumns 0
    (∀ t, treeScore X (T t) = 1) ∧
    (∑ _ : Fin n, unitMessage X (T 0) true) =
      finiteMinimum (fun t => ∑ _ : Fin n, unitMessage X (T t) true) + n := by
  exact CompartmentProfilesProof.local_choice_sharp n

/-- `relax` Minimizing a single site over all topologies gives one exact set-valued terminal. -/
theorem unit_coordinate {A T : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype T] [Nonempty T] (cost : T → A → ℕ) (p : A) :
    let m := fun r => finiteMinimum fun t => cost t r
    finiteMinimum (fun t => finiteMinimum fun r => cost t r + unitChange p r) =
      finiteMinimum m + (if p ∈ rootSet m then 0 else 1) := by
  exact CompartmentProfilesProof.unit_coordinate cost p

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
  exact CompartmentProfilesProof.unit_box_criterion offset roots h a B hB

/-- `boxes` With equal internal costs, covering the coordinate product is necessary and sufficient. -/
theorem common_offset_terminal {A J T : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype J] [Fintype T] [Nonempty T] (c : ℕ) (S : T → J → Finset A) (h : ∀ t j, (S t j).Nonempty) :
    let B := fun j => univ.biUnion (fun t => S t j)
    (∀ x, unitEnvelope (fun _ => c) S x = unitProfile c B x) ↔
      (∀ x : J → A, (∀ j, x j ∈ B j) → ∃ t, ∀ j, x j ∈ S t j) := by
  exact CompartmentProfilesProof.common_offset_terminal c S h

/-- `two` Simultaneous topology choice produces a binary profile without an additive representation. -/
theorem smallest_binary_coupling :
    freeTripleProfile false false = 2 ∧ freeTripleProfile false true = 2 ∧
      freeTripleProfile true false = 2 ∧ freeTripleProfile true true = 3 ∧
      ¬ ∃ (a : ℝ) (f g : Bool → ℝ),
        ∀ x y, (freeTripleProfile x y : ℝ) = a + f x + g y := by
  exact CompartmentProfilesProof.smallest_binary_coupling

/-- `many` Every binary exterior word has an explicit score for each represented topology. -/
theorem external_profile {k : ℕ} (hk : 0 < k) (a : Association k) (x : ExternalWord k) :
    externalProfile a x = blockFloor k + ∑ i, wordPenalty a x i := by
  exact CompartmentProfilesProof.external_profile hk a x

/-- `many` A designated exterior word penalizes exactly the blocks with the wrong resolution. -/
theorem private_block_scores {k : ℕ} (hk : 0 < k)
    (association desired : Fin k → Fin 3) :
    blockProfile association desired = blockFloor k +
      (Finset.univ.filter fun j => association j ≠ desired j).card := by
  exact CompartmentProfilesProof.private_block_scores hk association desired

/-- `many` Every one of the legal topologies is necessary in an exact retained list. -/
theorem explicit_profile_list_requires_every_topology {k : ℕ} (hk : 0 < k)
    (kept : Finset (Fin k → Fin 3)) (hkept : kept.Nonempty)
    (h : ∀ desired, kept.inf' hkept (fun association => blockProfile association desired) =
      blockFloor k) :
    kept = Finset.univ ∧ kept.card = 3 ^ k := by
  exact CompartmentProfilesProof.explicit_profile_list_requires_every_topology hk kept hkept h

/-- `many` The exact envelope factors into the excess number of ones in each block. -/
theorem block_factorization {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    blockEnvelope x = blockFloor k + ∑ i : Fin k, excess (fun j => x (i,j)) := by
  exact CompartmentProfilesProof.block_factorization hk x

/-- `obstruction` The join and meet of the designated words expose their Hamming distance. -/
theorem crossing_values {k : ℕ} (hk : 0 < k) (a b : Association k) :
    blockEnvelope (indicatorWord a) = blockFloor k ∧
    blockEnvelope (commonWord a b) = blockFloor k ∧
    blockEnvelope (joinedWord a b) = blockFloor k + dissimilarity a b := by
  exact CompartmentProfilesProof.crossing_values hk a b

/-- `obstruction` Any additive profile tight at both designated words forces nearby associations. -/
theorem additive_diameter {k : ℕ} (hk : 0 < k) (c : ℝ) (u : BlockSite k → Bool → ℝ)
    (a b : Association k) (ε : ℝ)
    (h : ∀ x, (blockEnvelope x:ℝ) - ε ≤ addClause c u x)
    (ha : addClause c u (indicatorWord a) ≤ blockFloor k + ε)
    (hb : addClause c u (indicatorWord b) ≤ blockFloor k + ε) :
    (dissimilarity a b:ℝ) ≤ 4*ε := by
  exact CompartmentProfilesProof.additive_diameter hk c u a b ε h ha hb

/-- `obstruction` Uniform error below one quarter requires at least three profiles per block multiplicatively. -/
theorem additive_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ) (he : ε < 1/4)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    3^k ≤ Fintype.card L := by
  exact CompartmentProfilesProof.additive_list_lower hk c u ε he h

/-- `obstruction` A weighted count bounds the size of approximate additive representations. -/
theorem approximate_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |additiveEnvelope c u x - (blockEnvelope x:ℝ)| ≤ ε)
    (z : ℝ) (hz : 1 ≤ z) :
    (3:ℝ)^k * z^(k-⌊4*ε⌋₊) ≤ Fintype.card L * (z+2)^k := by
  exact CompartmentProfilesProof.approximate_list_lower hk c u ε h z hz

/-- `obstruction` The represented topologies give an exact additive list of size three to the power k. -/
theorem additive_list_upper {k : ℕ} (hk : 0 < k) :
    Fintype.card (Association k) = 3^k ∧
    ∀ x : ExternalWord k, additiveEnvelope (fun _ => blockFloor k) representedCosts x =
      (blockEnvelope x:ℝ) := by
  exact CompartmentProfilesProof.additive_list_upper hk

/-- `anchor` Optimizing the common neighbor of repeated exterior leaves preserves additive list size. -/
theorem anchored_envelope {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (c : L → ℝ)
    (u : L → BlockSite k → Bool → ℝ) (x : ExternalWord k) :
    anchored (additiveEnvelope c u) x =
      additiveEnvelope c (fun l => effectiveTable (u l)) x := by
  exact CompartmentProfilesProof.anchored_envelope c u x

/-- `anchor` Two equal ordinary leaves realize each true binary score. -/
theorem anchor_recovery {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    anchored (fun y => (blockEnvelope y:ℝ)) x = blockEnvelope x := by
  exact CompartmentProfilesProof.anchor_recovery hk x

/-- `anchor` Approximation on actual two-leaf exteriors already forces the full exact list at small error. -/
theorem anchored_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ) (he : ε < 1/4)
    (h : ∀ x, |anchored (additiveEnvelope c u) x -
      anchored (fun y => (blockEnvelope y:ℝ)) x| ≤ ε) :
    3^k ≤ Fintype.card L := by
  exact CompartmentProfilesProof.anchored_list_lower hk c u ε he h

/-- `uniform` Every single additive profile has worst absolute error at least k over three. -/
theorem single_profile_lower {k : ℕ} (hk : 0 < k) (c : ℝ)
    (u : BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |addClause c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    (k:ℝ)/3 ≤ ε := by
  exact CompartmentProfilesProof.single_profile_lower hk c u ε h

/-- `uniform` Slope two thirds and a common offset attain the minimax error. -/
theorem single_profile_upper {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    |addClause ((blockFloor k:ℝ) - k/3) (slopeTable k) x - (blockEnvelope x:ℝ)| ≤ (k:ℝ)/3 := by
  exact CompartmentProfilesProof.single_profile_upper hk x

/-- `overlap` Every overlapping subproblem prefers a quartet different from the full optimum. -/
theorem overlapping_quartets :
    (∀ t, referenceScores univ t = (![6,8,8] : Fin 3 → ℕ) t) ∧
    (∀ i t, referenceScores {i} t = (![4,3,4] : Fin 3 → ℕ) t) := by
  exact CompartmentProfilesProof.overlapping_quartets

/-- `fold` The permitted states and offset encode the entire binary message. -/
theorem fitch_message {X : Type} (col : X → Bool) (t : CompartmentProfiles.Tree X) (p : Bool) :
    maskCost (fitchFold (binaryTip ∘ col) t) p = unitMessage col t p := by
  exact CompartmentProfilesProof.fitch_message col t p

/-- `fold` Reusing group summaries preserves the total score on every binary backbone. -/
theorem backbone_score {X I J : Type} [Fintype J] (cols : J → X → Bool)
    (groups : I → CompartmentProfiles.Tree X) (t : CompartmentProfiles.Tree I) :
    (∑ j, treeScore (cols j) (graft groups t)) =
      ∑ j, (fitchFold (fun i => fitchFold (binaryTip ∘ cols j) (groups i)) t).2 := by
  exact CompartmentProfilesProof.backbone_score cols groups t

end CompartmentProfilesResult
