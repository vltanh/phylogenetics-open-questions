module

public import AstralRatio.Bounds
public import AstralRatio.InstanceTrees
public import AstralRatio.ForcedGeometry
public import AstralRatio.Score
public import AstralRatio.Quantitative
public import AstralRatio.Topology

@[expose] public section

namespace AstralRatio

open AstralHierarchy

variable {k H m : ℕ}

/-- Literal quartet states of a rooted binary tree with its designated external
    outgroup. The fourth value records no displayed resolution; no such value
    occurs in any input. Candidates remain actual binary hierarchies. -/
noncomputable def actualTable (t : AstralHierarchy.Tree (Taxon k H m)) : Support k H (m+1) → Fin 4 :=
  fun q => stateOn (some t) (quartetEmbedding q)

/-- The common taxon set is represented by a rooted tree plus one external leaf. -/
def IsPhylogenetic (t : AstralHierarchy.Tree (Taxon k H m)) : Prop :=
  Valid t ∧ leaves t = (Finset.univ : Finset (Taxon k H m)).erase (rootTaxon k H m)

/-- The internal sentinel is excluded for every candidate in the actual
    phylogenetic domain, so these coordinates are ordinary resolved quartets. -/
theorem phylogenetic_table_resolved (t : AstralHierarchy.Tree (Taxon k H m))
    (ht : IsPhylogenetic t) (q : Support k H (m+1)) : (actualTable t q).val<3 :=
  full_tree_state_resolved t ht.1 ht.2 q

/-- Exactly the original union-of-input-splits search space, expressed using
    clusters oriented away from a fixed external outgroup. -/
def UnionEligible (hk : 2 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m)) : Prop :=
  IsPhylogenetic t ∧ ∀ S ∈ clusters t, ∃ i : Fin k, S ∈ clusters (inputInstance k H m hk i)

noncomputable def actualCost (t : AstralHierarchy.Tree (Taxon k H m)) : ℚ := profileCost (actualTable t)

noncomputable def treeDistance (s t : AstralHierarchy.Tree (Taxon k H m)) : ℚ :=
  hamming (actualTable s) (actualTable t)

@[simp] theorem central_actualTable (hk : 2 ≤ k) :
    actualTable (centralInstance k H m hk) = truth := by
  funext q
  exact centralInstance_state hk q

@[simp] theorem input_actualTable (hk : 2 ≤ k) (i : Fin k) :
    actualTable (inputInstance k H m hk i) = fun q => ballot q i := by
  funext q
  exact inputInstance_state hk q i

/-- The distance sum is indexed by every unordered four-taxon set exactly
    once. The canonical ordering is supplied by the proved support bijection. -/
theorem treeDistance_quartet_sum (s t : AstralHierarchy.Tree (Taxon k H m)) :
    treeDistance s t = ∑ S : QuartetSet k H m,
      if actualTable s ((supportEquivQuartets k H m).symm S) =
         actualTable t ((supportEquivQuartets k H m).symm S) then (0 : ℚ) else 1 := by
  classical
  unfold treeDistance hamming
  apply Fintype.sum_equiv (supportEquivQuartets k H m)
  intro q
  simp

theorem actualCost_distance_sum (hk : 2 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m)) :
    actualCost t = ∑ i : Fin k, treeDistance (inputInstance k H m hk i) t := by
  classical
  unfold actualCost profileCost siteProfileCost treeDistance hamming
  simp_rw [input_actualTable]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : ballot q i = actualTable t q <;> simp [delta, h]

theorem central_phylogenetic (hk : 2 ≤ k) :
    IsPhylogenetic (centralInstance k H m hk) :=
  ⟨centralInstance_valid k H m hk, leaves_centralInstance k H m hk⟩

theorem input_eligible (hk : 2 ≤ k) (i : Fin k) :
    UnionEligible hk (inputInstance k H m hk i) := by
  refine ⟨⟨inputInstance_valid k H m hk i, leaves_inputInstance k H m hk i⟩, ?_⟩
  intro S hS
  exact ⟨i,hS⟩

/-- Every eligible actual binary tree contains an actual crossing cluster.
    This uses the proved maximality of binary hierarchies, not a promise about
    the candidate's quartet table. -/
theorem eligible_crossing (hk : 2 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m))
    (ht : UnionEligible hk t) :
    ∃ i : Fin k, insert (pTag i) (blockC k H m) ∈ clusters t := by
  apply candidate_has_crossing (tailD k H m) (AminusInstance k H m hk)
    (Cinstance k H m) pTag (blockA k H m) (blockC k H m) t
  · exact fun i => pTag_mem_blockA i
  · rw [blockA_card]
    omega
  · exact blockC_nonempty k H m
  · exact fun i => leaves_AminusInstance k H m hk i
  · exact leaves_Cinstance k H m
  · exact blockA_blockC_disjoint k H m
  · rw [ht.1.2]
    exact blockA_subset_source k H m
  · intro S hS
    obtain ⟨i,hi⟩ := ht.2 S hS
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩

theorem central_instance_cost (hk : 2 ≤ k) :
    actualCost (centralInstance k H m hk) = instanceOpt k H (m+1) := by
  rw [actualCost, central_actualTable, central_profile_cost]

/-- Exact unrestricted optimum for the literal tree family. -/
theorem central_instance_optimal (hk : 3 ≤ k) :
    IsPhylogenetic (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ∧
    actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) = instanceOpt k H (m+1) ∧
    ∀ t : AstralHierarchy.Tree (Taxon k H m), IsPhylogenetic t →
      instanceOpt k H (m+1) ≤ actualCost t := by
  exact ⟨central_phylogenetic (by omega), central_instance_cost (by omega),
    fun t _ => central_profile_optimal hk (actualTable t)⟩

theorem first_instance_cost (hk : 3 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0) :
    actualCost (inputInstance k H m (by omega) i₀) =
      instanceOpt k H (m+1) + instanceGap k H (m+1) := by
  rw [actualCost, input_actualTable]
  exact first_profile_attains hk i₀ h₀

theorem restricted_instance_lower (hk : 3 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m))
    (ht : UnionEligible (by omega) t) :
    instanceOpt k H (m+1) + instanceGap k H (m+1) ≤ actualCost t := by
  obtain ⟨i,hi⟩ := eligible_crossing (by omega) t ht
  exact forced_profile_lower hk i (actualTable t)
    (fun q hq => forced_state_diff i t ht.1.1 hi q hq)

/-- Exact optimum over every binary tree assembled from the union of input
    splits, including candidates that combine splits from different inputs. -/
theorem restricted_instance_optimum (hk : 3 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0) :
    UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) ∧
    actualCost (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) =
      instanceOpt k H (m+1) + instanceGap k H (m+1) ∧
    ∀ t : AstralHierarchy.Tree (Taxon k H m), UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) t →
      instanceOpt k H (m+1) + instanceGap k H (m+1) ≤ actualCost t := by
  exact ⟨input_eligible (by omega) i₀, first_instance_cost hk i₀ h₀,
    fun t ht => restricted_instance_lower hk t ht⟩

theorem central_instance_unique_table (hk : 4 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m))
    (heq : actualCost t = instanceOpt k H (m+1)) :
    actualTable t = actualTable (centralInstance k H m (by omega)) := by
  rw [central_actualTable]
  exact central_profile_unique hk (actualTable t) heq

theorem third_movable (hk : 3 ≤ k) (i₀ i : Fin k) (h₀ : i₀.val=0) :
    ∃ y : Fin k, y ≠ i₀ ∧ y ≠ i := by
  by_cases hi : i.val=1
  · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      omega
  · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      omega

/-- Equality forces the full literal quartet table of the first input. -/
theorem restricted_instance_unique_table (hk : 4 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0)
    (t : AstralHierarchy.Tree (Taxon k H m)) (ht : UnionEligible (by omega) t)
    (heq : actualCost t = instanceOpt k H (m+1) + instanceGap k H (m+1)) :
    actualTable t = actualTable (inputInstance k H m (by omega) i₀) := by
  rw [input_actualTable]
  obtain ⟨i,hi⟩ := eligible_crossing (by omega) t ht
  by_cases hii : i=i₀
  · subst i
    exact equality_first_table hk i₀ h₀ (actualTable t)
      (fun q hq => forced_state_matches i₀ t ht.1.1 hi q hq) heq
  · obtain ⟨y,hy₀,hyi⟩ := third_movable (by omega) i₀ i h₀
    let c : Fin (m+1) := ⟨0, by omega⟩
    let q := extraSupport (H:=H) i₀ i y hii hy₀ hyi c
    have hstrict := forced_profile_strict hk i (actualTable t)
      (fun q hq => forced_state_diff i t ht.1.1 hi q hq) q
      (extra_not_forced i₀ i y hii hy₀ hyi c i)
      (extra_forced_diff i₀ i y hii hy₀ hyi c h₀ t ht.1.1 hi)
    change instanceOpt k H (m+1) + instanceGap k H (m+1) < actualCost t at hstrict
    rw [heq] at hstrict
    exact False.elim (lt_irrefl _ hstrict)

/-- Unique unrestricted labelled topology, expressed as equality of the
    complete cluster systems relative to the common outgroup. -/
theorem central_instance_unique (hk : 4 ≤ k) (t : AstralHierarchy.Tree (Taxon k H m))
    (ht : IsPhylogenetic t) (heq : actualCost t = instanceOpt k H (m+1)) :
    clusters t = clusters (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hk))) := by
  apply clusters_eq_of_support_states t (centralInstance k H m (by omega))
    ht.1 (centralInstance_valid k H m (by omega))
  · rw [ht.2,leaves_centralInstance]
  · rw [ht.2]
    exact Finset.notMem_erase _ _
  · intro q
    exact congrFun (central_instance_unique_table hk t heq) q

/-- Unique restricted labelled topology. Child ordering in the tree datatype
    is deliberately immaterial: equality is equality of all labelled clusters. -/
theorem restricted_instance_unique (hk : 4 ≤ k) (i₀ : Fin k) (h₀ : i₀.val=0)
    (t : AstralHierarchy.Tree (Taxon k H m)) (ht : UnionEligible (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hk)) t)
    (heq : actualCost t = instanceOpt k H (m+1) + instanceGap k H (m+1)) :
    clusters t = clusters (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hk)) i₀) := by
  apply clusters_eq_of_support_states t (inputInstance k H m (by omega) i₀)
    ht.1.1 (inputInstance_valid k H m (by omega) i₀)
  · rw [ht.1.2,leaves_inputInstance]
  · rw [ht.1.2]
    exact Finset.notMem_erase _ _
  · intro q
    exact congrFun (restricted_instance_unique_table hk i₀ h₀ t ht heq) q

/-- Finite-k medoid upper bound for arbitrary literal tree profiles. The
    union-of-input-clusters condition automatically admits every input. -/
theorem universal_tree_profile_bound (hk : 0 < k)
    (inputs : Fin k → AstralHierarchy.Tree (Taxon k H m)) (center : AstralHierarchy.Tree (Taxon k H m)) :
    ∃ i : Fin k, (k : ℚ) * (∑ j, treeDistance (inputs j) (inputs i)) ≤
      2 * ((k : ℚ)-1) * (∑ j, treeDistance (inputs j) center) := by
  obtain ⟨i,hi⟩ := medoid_bound treeDistance k hk inputs center
    (fun t => hamming_self (actualTable t))
    (fun s t => hamming_symm (actualTable s) (actualTable t))
    (fun s t u => hamming_triangle (actualTable s) (actualTable t) (actualTable u))
  refine ⟨i,?_⟩
  simpa only [treeDistance, hamming_symm (actualTable (inputs i))] using hi

/-- With two inputs either input is an exact median. This includes the
    k=2 endpoint of the sharp approximation theorem. -/
theorem two_input_median {X : Type*} (d : X → X → ℚ) (s t center : X)
    (hself : ∀ x, d x x=0) (hsymm : ∀ x y, d x y=d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y+d y z) :
    d s s+d t s=d s t ∧ d s t ≤ d s center+d t center := by
  constructor
  · rw [hself,hsymm t s,zero_add]
  · simpa only [hsymm center t] using htriangle s center t

/-- A positive two-input example on four actual taxa; the two binary inputs
    have different quartet resolutions. -/
theorem two_input_positive_example :
    actualCost (inputInstance 2 0 0 (by decide) (0 : Fin 2))=1 := by
  rw [actualCost, input_actualTable]
  let secondPartner : ForcedDouble 2 1 (0 : Fin 2) := (⟨1, by decide⟩, 0, 0)
  let firstPartner : ForcedDouble 2 1 (1 : Fin 2) := (⟨0, by decide⟩, 0, 0)
  let q : Support 2 0 1 := doubleSupport 0 secondPartner
  have hcard : Fintype.card (Support 2 0 1) = 1 := by
    rw [Fintype.card_congr (supportEquivQuartets 2 0 0)]
    norm_num [QuartetSet, Taxon, Finset.card_powersetCard, Fintype.card_sum, Fintype.card_fin]
  have hsub : Subsingleton (Support 2 0 1) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hwhole : (Finset.univ : Finset (Support 2 0 1)) = {q} := by
    ext s
    simp [hsub.allEq s q]
  have hzero : ballot q 0 = 1 := double_ballot_lt 0 secondPartner (by decide)
  have hone : ballot q 1 = 2 := by
    rw [hsub.allEq q (doubleSupport 1 firstPartner)]
    exact double_ballot_gt 1 firstPartner (by decide)
  rw [profileCost, hwhole, Finset.sum_singleton, siteProfileCost, Fin.sum_univ_two, hzero, hone]
  norm_num [delta]

/-- Actual profiles on finitely many explicitly tagged taxa attain ratios
    arbitrarily close to 2−2/k for each fixed k≥3. Both comparison values are
    proved optima over their actual tree domains in the statement itself. -/
theorem fixed_k_sharpness (k : ℕ) (hk : 3 ≤ k) (ε : ℚ) (hε : 0<ε) :
    ∃ H m : ℕ, ∃ i₀ : Fin k,
      i₀.val=0 ∧
      IsPhylogenetic (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ∧
      UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) ∧
      0 < actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ∧
      (∀ t : AstralHierarchy.Tree (Taxon k H m), IsPhylogenetic t →
        actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) ≤ actualCost t) ∧
      (∀ t : AstralHierarchy.Tree (Taxon k H m), UnionEligible (Nat.le_trans (Nat.le_succ 2) hk) t →
        actualCost (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) ≤ actualCost t) ∧
      sharpFactor k - ε <
        actualCost (inputInstance k H m (Nat.le_trans (Nat.le_succ 2) hk) i₀) /
          actualCost (centralInstance k H m (Nat.le_trans (Nat.le_succ 2) hk)) := by
  obtain ⟨t,ht,hclose⟩ := sharp_family k hk ε hε
  have hm : t-1+1=t := by omega
  let i₀ : Fin k := ⟨0, by omega⟩
  refine ⟨t,t-1,i₀,rfl,central_phylogenetic (by omega),input_eligible (by omega) i₀,?_,?_,?_,?_⟩
  · rw [central_instance_cost,hm]
    exact baseline_positive k t hk ht
  · intro s hs
    rw [central_instance_cost]
    exact central_profile_optimal hk (actualTable s)
  · intro s hs
    rw [first_instance_cost hk i₀ rfl]
    exact restricted_instance_lower hk s hs
  · rw [first_instance_cost hk i₀ rfl,central_instance_cost,hm]
    exact hclose

/-- A polynomial-size concrete family witnessing the universal factor-two
    lower bound with the stronger finite estimate 2−3/k. -/
theorem quadratic_actual_ratio (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (Taxon k (k^2) (k^2-1))=k+3*k^2 ∧
    (2 : ℚ)-3/k <
      actualCost (inputInstance k (k^2) (k^2-1) (Nat.le_trans (Nat.le_succ 2) hk) ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩) /
        actualCost (centralInstance k (k^2) (k^2-1) (Nat.le_trans (Nat.le_succ 2) hk)) := by
  have hpow : 1 ≤ k^2 := by nlinarith
  have hm : k^2-1+1=k^2 := by omega
  constructor
  · exact quadratic_taxon_card k hk
  · rw [first_instance_cost hk (⟨0,by omega⟩ : Fin k) rfl,central_instance_cost,hm]
    exact quadratic_ratio_lower k hk

end AstralRatio
