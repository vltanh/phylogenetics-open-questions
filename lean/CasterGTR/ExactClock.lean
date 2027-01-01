module

public import CasterGTR.WeightedTrace
public import CasterGTR.RepeatedTree
import Caster.Foundations.SiteLawAux
import Caster.Hudson.PairUnit.BridgeH3

/-!
# Agreement at a strict molecular clock

Mark the sampled leaves and restrict each population to their lineages.
Before the species divergence each marked lineage passes through unchanged.
From divergence to coalescence the restricted population follows Kingman's law.
The excess waiting time is exponential, so averaging the weighted transition trace
over this time gives a strictly decreasing function of divergence time
for any nonzero reversible generator with positive equilibrium frequencies.
Choosing the state weights equal to the frequencies gives ordinary agreement.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Phylogenetics Caster Wastral

namespace CasterGTR.ExactClock

variable {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  {σ : SpeciesTree X} {π w : α → ℝ} {Q : Matrix α α ℝ} {rate h : ℝ}

section Population

private abbrev Draw (X : Type*) [Fintype X] := Finset X → PopSources (Fintype.card X)

private def draws (X : Type*) [Fintype X] [DecidableEq X] : Measure (Draw X) :=
  Measure.pi fun _ : Finset X => popLaw (Fintype.card X)

private instance : IsProbabilityMeasure (draws X) := by
  unfold draws
  infer_instance

private def marked (σ : SpeciesTree X) (g : X → Option (Fin 4)) (A : Finset X) (η : Draw X) :=
  forestObs (restrictForest g 0 (mscLineages σ (ofPopSources η) A))

private def entering (σ : SpeciesTree X) (g : X → Option (Fin 4)) (A : Finset X) (η : Draw X) :=
  forestObs (restrictForest g 0 (enteringLineages σ (ofPopSources η) A))

variable {g : X → Option (Fin 4)} {A B : Finset X} {a b : X}

private theorem marked_measurable (hA : A ∈ σ.clusters) : Measurable (marked σ g A) :=
  (goodForest_mscLineages σ _ rfl hA).2.measurable_forestObs_restrictForest g 0

private theorem marked_step (hg : ∀ x x' i, g x = some i → g x' = some i → x = x')
    (hA : A ∈ σ.clusters) :
    (draws X).map (marked σ g A) = ((draws X).map (entering σ g A)).bind
      (kingmanLaw (speciesHeight σ A) (populationTop σ A)) := by
  have := cons_nonempty_of_speciesTree σ
  unfold marked entering draws
  simp_rw [mscLineages_eq_popRun σ _ A, popSources_ofPopSources]
  have hstep := pi_map_forestObs_restrictForest_popRun A
    (goodForest_mscLineages σ _ rfl hA).1
    (fun η d => enteringLineages_congr σ fun B _ hBA => by
      simp only [popSources_ofPopSources]
      exact Function.update_of_ne (ne_of_lt hBA) _ _)
    (fun η => validForest_enteringLineages σ _ hA)
    (fun η => (validForest_enteringLineages σ _ hA).length_le.trans (Nat.le_succ _))
    hg 0 (populationTop σ A) (speciesHeight σ A)
  rwa [sub_zero, shiftTop_zero] at hstep

private theorem entering_one_child (hA2 : 2 ≤ A.card) (hB : B ∈ childClusters σ.clusters A)
    (hother : ∀ x ∈ A, x ∉ B → g x = none) :
    entering σ g A = marked σ g B := by
  funext η
  unfold entering marked
  rw [enteringLineages, ite_eq_right (by omega), List.nil_append, restrictForest_flatMap]
  refine forestObs_perm (flatMap_perm_of_eq_nil (nodup_toList _) (mem_toList.2 hB) ?_)
  intro C hC hCB
  have hC' := mem_toList.1 hC
  refine restrictForest_mscLineages_eq_nil _ _ _ (mem_childClusters.1 hC').1 fun x hx => ?_
  exact hother x ((mem_childClusters.1 hC').2.1.subset hx)
    (disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters hC' hB hCB) hx)

/-- A marked lineage alone in its population retains its sampling height. -/
private theorem marked_single (hg : ∀ x x' i, g x = some i → g x' = some i → x = x')
    {i : Fin 4} (ha : g a = some i) (hA : A ∈ σ.clusters) (haA : a ∈ A)
    (hn : ∀ x ∈ A, x ≠ a → g x = none) :
    (draws X).map (marked σ g A) = Measure.dirac (leafObs i (speciesHeight σ {a})) := by
  induction n : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  rw [marked_step hg hA]
  suffices (draws X).map (entering σ g A) = Measure.dirac (leafObs i (speciesHeight σ {a})) by
    rw [this, Measure.dirac_bind (measurable_kingmanLaw _ _), kingmanLaw_leafObs]
  by_cases h1 : A.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    obtain rfl := mem_singleton.1 haA
    have e : entering σ g {a} = fun _ => leafObs i (speciesHeight σ {a}) := by
      funext η
      have hline : restrictLineage g 0 (TimedTree.leaf a (speciesHeight σ {a})) =
          some (TimedTree.leaf i (speciesHeight σ {a})) := by
        rw [restrictLineage, TimedTree.lower_leaf, TimedTree.induce_leaf, ha, sub_zero]
        rfl
      simp [entering, enteringLineages, σ.isHierarchy.childClusters_singleton a,
        Wastral.restrictForest, hline, leafObs]
    rw [e, Measure.map_const, measure_univ, one_smul]
  · have h2 : 2 ≤ A.card := by
      have := card_pos.2 (σ.nonempty_of_mem A hA)
      omega
    obtain ⟨B, hB, haB⟩ := σ.isHierarchy.exists_mem_childClusters h2 haA
    have hBc := mem_childClusters.1 hB
    rw [entering_one_child h2 hB (g := g) (fun x hx hxB => hn x hx (fun e => hxB (e ▸ haB)))]
    exact ih B.card (n ▸ card_lt_card hBc.2.1) hBc.1 haB
      (fun x hx => hn x (hBc.2.1.subset hx)) rfl

/-- Reserve labels `0` and `1` in the state space of the restricted Kingman law. -/
private def label (a b x : X) : Option (Fin 4) :=
  if x = a then some 0 else if x = b then some 1 else none

omit [Fintype X] in
private theorem label_inj (a b : X) :
    ∀ x x' i, label a b x = some i → label a b x' = some i → x = x' := by
  intro x x' i
  unfold label
  split_ifs <;> simp_all <;> grind

private theorem divergence (hA : A ∈ σ.clusters) (hB : B ∈ childClusters σ.clusters A)
    (haB : a ∈ B) (hbA : b ∈ A) (hbB : b ∉ B) :
    speciesHeight σ {a, b} = speciesHeight σ A := by
  have haA := (mem_childClusters.1 hB).2.1.subset haB
  refine speciesHeight_eq_of_forall_subset σ (insert_subset haA (singleton_subset_iff.mpr hbA))
    fun C hC hC' => ?_
  have haC := hC' (mem_insert_self _ _)
  have hbC := hC' (mem_insert_of_mem (mem_singleton_self _))
  by_contra h
  have hCA := (σ.isHierarchy.subset_or_subset_of_mem hC hA haC haA).resolve_right h
  have hBC := (σ.isHierarchy.subset_or_subset_of_mem (mem_childClusters.1 hB).1
    hC haB haC).resolve_right (fun h => hbB (h hbC))
  exact (mem_childClusters.1 hB).2.2 C hC
    (ssubset_of_subset_of_ne hBC (fun e => hbB (e ▸ hbC)))
    (ssubset_of_subset_of_ne hCA (fun e => h (e ▸ Subset.rfl)))

private def start (σ : SpeciesTree X) (a b : X) : List (TimedTree (Fin 4)) :=
  [.leaf 0 (speciesHeight σ {a}), .leaf 1 (speciesHeight σ {b})]

/-- In separate child populations each marked lineage is still a single sampled leaf. -/
private theorem first_population (hab : a ≠ b) (hA2 : 2 ≤ A.card)
    (hB : B ∈ childClusters σ.clusters A) {C : Finset X}
    (hC : C ∈ childClusters σ.clusters A) (hne : B ≠ C) (haB : a ∈ B) (hbC : b ∈ C) :
    (draws X).map (entering σ (label a b) A) = Measure.dirac (forestObs (start σ a b)) := by
  have hd := σ.isHierarchy.disjoint_of_mem_childClusters hB hC hne
  have hBa := (mem_childClusters.1 hB).1
  have hCa := (mem_childClusters.1 hC).1
  have hleft : ∀ᵐ η ∂draws X,
      marked σ (label a b) B η = leafObs 0 (speciesHeight σ {a}) := by
    refine ae_of_ae_map (marked_measurable hBa (g := label a b)).aemeasurable
      (p := fun o => o = leafObs 0 (speciesHeight σ {a})) ?_
    rw [marked_single (label_inj a b) (i := 0) (by simp [label]) hBa haB (fun x hx hxa => by
      have hxb : x ≠ b := fun e => disjoint_left.1 hd hx (e ▸ hbC)
      simp [label, hxa, hxb]), ae_dirac_eq]
    exact rfl
  have hright : ∀ᵐ η ∂draws X,
      marked σ (label a b) C η = leafObs 1 (speciesHeight σ {b}) := by
    refine ae_of_ae_map (marked_measurable hCa (g := label a b)).aemeasurable
      (p := fun o => o = leafObs 1 (speciesHeight σ {b})) ?_
    rw [marked_single (label_inj a b) (i := 1) (by simp [label, hab.symm]) hCa hbC
      (fun x hx hxb => by
        have hxa : x ≠ a := fun e => disjoint_left.1 hd (e ▸ haB) hx
        simp [label, hxa, hxb]), ae_dirac_eq]
    exact rfl
  have hentry : entering σ (label a b) A =ᵐ[draws X] fun _ => forestObs (start σ a b) := by
    filter_upwards [hleft, hright] with η hη hη'
    have hjoin : entering σ (label a b) A η =
        (marked σ (label a b) B η).union (marked σ (label a b) C η) := by
      unfold entering marked
      rw [enteringLineages, ite_eq_right (by omega), List.nil_append, restrictForest_flatMap,
        ← forestObs_append]
      refine forestObs_perm (flatMap_perm_of_eq_nil₂ (nodup_toList _) (mem_toList.2 hB)
        (mem_toList.2 hC) hne ?_)
      intro D hD hDB hDC
      have hD' := mem_toList.1 hD
      refine restrictForest_mscLineages_eq_nil _ _ _ (mem_childClusters.1 hD').1 fun x hx => ?_
      have hxa : x ≠ a := fun e => disjoint_left.1
        (σ.isHierarchy.disjoint_of_mem_childClusters hD' hB hDB) hx (e ▸ haB)
      have hxb : x ≠ b := fun e => disjoint_left.1
        (σ.isHierarchy.disjoint_of_mem_childClusters hD' hC hDC) hx (e ▸ hbC)
      simp [label, hxa, hxb]
    rw [hjoin, hη, hη', leafObs, leafObs, ← forestObs_append]
    rfl
  rw [Measure.map_congr hentry, Measure.map_const, measure_univ, one_smul]

/-- Once both marked taxa are present, successive populations compose into the
Kingman law from their species divergence to the current population top. -/
private theorem marked_pair (hab : a ≠ b) (hA : A ∈ σ.clusters) (haA : a ∈ A) (hbA : b ∈ A) :
    (draws X).map (marked σ (label a b) A) =
      kingmanLaw (speciesHeight σ {a, b}) (populationTop σ A) (forestObs (start σ a b)) := by
  induction n : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  have h2 : 2 ≤ A.card := one_lt_card.2 ⟨a, haA, b, hbA, hab⟩
  obtain ⟨B, hB, haB⟩ := σ.isHierarchy.exists_mem_childClusters h2 haA
  rw [marked_step (label_inj a b) hA]
  by_cases hbB : b ∈ B
  · have hBc := mem_childClusters.1 hB
    rw [entering_one_child h2 hB (g := label a b) (fun x _ hxB => by
      have hxa : x ≠ a := fun e => hxB (e ▸ haB)
      have hxb : x ≠ b := fun e => hxB (e ▸ hbB)
      simp [label, hxa, hxb]), ih B.card (n ▸ card_lt_card hBc.2.1) hBc.1 haB hbB rfl,
      populationTop_of_mem_childClusters σ hA hB]
    exact kingmanLaw_bind_kingmanLaw _
      (speciesHeight_mono σ (insert_subset haA (singleton_subset_iff.mpr hbA)))
      (speciesHeight_le_populationTop σ hA)
  · obtain ⟨C, hC, hbC⟩ := σ.isHierarchy.exists_mem_childClusters h2 hbA
    have hne : B ≠ C := fun e => hbB (e ▸ hbC)
    rw [first_population hab h2 hB hC hne haB hbC,
      Measure.dirac_bind (measurable_kingmanLaw _ _), divergence hA hB haB hbA hbB]

end Population

section Projection

open TimedTree

variable {a b : X} {g : X → Option (Fin 4)} {T : TimedTree X}

omit [Fintype X] in
private theorem single_restriction {i : Fin 4} (ha : g a = some i) (hT : T.Built)
    (hat : a ∈ T.tree.leafSet) (hn : ∀ x ∈ T.tree.leafSet, x ≠ a → g x = none) :
    restrictLineage g 0 T = some (.leaf i (T.height {a})) := by
  induction hT with
  | leaf x t =>
    rw [tree_leaf, GeneTree.leafSet_leaf, mem_singleton] at hat
    subst x
    rw [restrictLineage, lower_leaf, induce_leaf, ha, sub_zero]
    rfl
  | @join u v t hu hv hd _ _ ihu ihv =>
    rw [leafSet_join] at hat hn
    rw [restrictLineage_join hd]
    rcases mem_union.1 hat with h | h
    · have hnone := restrictLineage_eq_none (T := v) (g := g) 0 (fun x hx =>
        hn x (mem_union_right _ (GeneTree.mem_leafSet.2 hx))
          (fun e => disjoint_left.1 hd (e ▸ h) (GeneTree.mem_leafSet.2 hx)))
      rw [hnone, ihu h (fun x hx => hn x (mem_union_left _ hx)),
        height_join_of_mem_left t hd (singleton_mem_clusters h)]
      rfl
    · have hnone := restrictLineage_eq_none (T := u) (g := g) 0 (fun x hx =>
        hn x (mem_union_left _ (GeneTree.mem_leafSet.2 hx))
          (fun e => disjoint_left.1 hd (GeneTree.mem_leafSet.2 hx) (e ▸ h)))
      rw [hnone, ihv h (fun x hx => hn x (mem_union_right _ hx)),
        height_join_of_mem_right t hd (singleton_mem_clusters h)]
      rfl

/-- Extract the MRCA height and sampling heights from a restricted genealogy. -/
private def heights (o : ForestObs (Fin 4)) : ℝ × ℝ × ℝ :=
  (o.2 {0, 1}, o.2 {0}, o.2 {1})

private theorem heights_measurable : Measurable heights :=
  ((measurable_pi_apply _).comp measurable_snd).prodMk
    (((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_pi_apply _).comp measurable_snd))

private theorem heights_join (t u v : ℝ) :
    heights (forestObs [(leaf 0 u).join (leaf 1 v) t]) = (t, u, v) ∧
    heights (forestObs [(leaf 1 v).join (leaf 0 u) t]) = (t, u, v) := by
  simp (config := {decide := true}) [heights, forestObs_singleton, height_join,
    GeneTree.leafSet_leaf, GeneTree.clusters, pair_comm (1 : Fin 4) 0]

omit [Fintype X] in
private theorem none_restriction (ha : a ∉ T.tree.leafSet) (hb : b ∉ T.tree.leafSet) :
    restrictLineage (label a b) 0 T = none := by
  refine restrictLineage_eq_none _ fun x hx => ?_
  have h := GeneTree.mem_leafSet.2 hx
  have hxa : x ≠ a := fun e => ha (e ▸ h)
  have hxb : x ≠ b := fun e => hb (e ▸ h)
  simp [label, hxa, hxb]

omit [Fintype X] in
private theorem left_restriction (hT : T.Built) (ha : a ∈ T.tree.leafSet)
    (hb : b ∉ T.tree.leafSet) :
    restrictLineage (label a b) 0 T = some (.leaf 0 (T.height {a})) := by
  refine single_restriction (by simp [label]) hT ha fun x hx hxa => ?_
  have hxb : x ≠ b := fun e => hb (e ▸ hx)
  simp [label, hxa, hxb]

omit [Fintype X] in
private theorem right_restriction (hT : T.Built) (ha : a ∉ T.tree.leafSet)
    (hb : b ∈ T.tree.leafSet) :
    restrictLineage (label a b) 0 T = some (.leaf 1 (T.height {b})) := by
  have hba : b ≠ a := fun e => ha (e ▸ hb)
  refine single_restriction (by simp [label, hba]) hT hb fun x hx hxb => ?_
  have hxa : x ≠ a := fun e => ha (e ▸ hx)
  simp [label, hxa, hxb]

omit [Fintype X] in
private theorem pair_restriction (hab : a ≠ b) (hT : T.Built) (ha : a ∈ T.tree.leafSet)
    (hb : b ∈ T.tree.leafSet) :
    heights (forestObs (Wastral.restrictForest (label a b) 0 [T])) =
      (T.mrcaHeight {a, b}, T.height {a}, T.height {b}) := by
  induction hT with
  | leaf x t =>
    rw [tree_leaf, GeneTree.leafSet_leaf, mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  | @join u v t hu hv hd hut hvt ihu ihv =>
    rw [leafSet_join] at ha hb
    have hsub := insert_subset ha (singleton_subset_iff.mpr hb)
    simp only [Wastral.restrictForest, List.filterMap_cons, List.filterMap_nil,
      restrictLineage_join hd, sub_zero] at ihu ihv ⊢
    rcases mem_union.1 ha with hau | hav <;> rcases mem_union.1 hb with hbu | hbv
    · have hp := insert_subset hau (singleton_subset_iff.mpr hbu)
      rw [none_restriction (disjoint_left.1 hd hau) (disjoint_left.1 hd hbu),
        mrcaHeight_join_left t hd hp (insert_nonempty _ _),
        min_eq_right ((Built.mrcaHeight_le_top (T := u) hp).trans hut),
        height_join_of_mem_left t hd (singleton_mem_clusters hau),
        height_join_of_mem_left t hd (singleton_mem_clusters hbu)]
      have hj : ∀ z : Option (TimedTree (Fin 4)), joinOpt z none t = z := by
        intro z
        cases z <;> rfl
      rw [hj]
      exact ihu hau hbu
    · have hbu := disjoint_left.1 hd.symm hbv
      have hav := disjoint_left.1 hd hau
      rw [left_restriction hu hau hbu, right_restriction hv hav hbv,
        mrcaHeight_join_of_not_subset t hsub
          (fun h => hbu (h (by simp))) (fun h => hav (h (by simp))),
        height_join_of_mem_left t hd (singleton_mem_clusters hau),
        height_join_of_mem_right t hd (singleton_mem_clusters hbv)]
      exact (heights_join _ _ _).1
    · have hau := disjoint_left.1 hd.symm hav
      have hbv := disjoint_left.1 hd hbu
      rw [right_restriction hu hau hbu, left_restriction hv hav hbv,
        mrcaHeight_join_of_not_subset t hsub
          (fun h => hau (h (by simp))) (fun h => hbv (h (by simp))),
        height_join_of_mem_right t hd (singleton_mem_clusters hav),
        height_join_of_mem_left t hd (singleton_mem_clusters hbu)]
      exact (heights_join _ _ _).2
    · have hp := insert_subset hav (singleton_subset_iff.mpr hbv)
      rw [none_restriction (disjoint_left.1 hd.symm hav) (disjoint_left.1 hd.symm hbv),
        mrcaHeight_join_right t hd hp (insert_nonempty _ _),
        min_eq_right ((Built.mrcaHeight_le_top (T := v) hp).trans hvt),
        height_join_of_mem_right t hd (singleton_mem_clusters hav),
        height_join_of_mem_right t hd (singleton_mem_clusters hbv)]
      exact ihv hav hbv

end Projection

section PairLaw

variable {a b : X}

private theorem first_wait : MeasurePreserving (fun s : PopSources 3 => (s 0).1)
    (popLaw 3) (expMeasure 1) := by
  have he := measurePreserving_eval
    (fun k : Fin 3 => (expMeasure (coalescenceRate ((k : ℕ) + 2))).prod
      (uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))) 0
  rw [← coalescenceRate_two]
  exact measurePreserving_fst.comp he

private theorem root_heights (σ : SpeciesTree X) (a b : X) (t : ℝ) :
    (kingmanLaw t ⊤ (forestObs (start σ a b))).map heights =
      (expMeasure 1).map fun w => (t + w, speciesHeight σ {a}, speciesHeight σ {b}) := by
  have hvalid : ValidForest (start σ a b) := by
    simp [start, ValidForest, lineageTaxa, GeneTree.leaves]
  have hm : Measurable fun s : PopSources 3 => forestObs (popRun ⊤ t (start σ a b) s) :=
    GoodForest.measurable_forestObs
      (GoodForest.popRun measurable_id ⊤ 0 measurable_const (GoodForest.const _))
  rw [kingmanLaw_forestObs hvalid, Measure.map_map heights_measurable hm,
    ← first_wait.map_eq, Measure.map_map (by fun_prop) first_wait.measurable]
  congr 1
  funext s
  simp only [Function.comp_apply, start, popRun, coalescePopulation, List.length_cons,
    List.length_nil, coalesceIn_two_lineages, WithTop.coe_lt_top, ite_true]
  exact (heights_join _ _ _).1

/-- Under the full coalescent the gene MRCA height has the law of the species
divergence height plus an exponential wait. The tip heights equal their sampling heights. -/
theorem pair_heights (σ : SpeciesTree X) {a b : X} (hab : a ≠ b) :
    MeasurePreserving (fun ω => ((mscGeneTree σ ω).mrcaHeight {a, b},
      (mscGeneTree σ ω).height {a}, (mscGeneTree σ ω).height {b})) (mscSourcesLaw X)
      ((expMeasure 1).map fun t => (speciesHeight σ {a, b} + t,
        speciesHeight σ {a}, speciesHeight σ {b})) := by
  have hm : Measurable (marked σ (label a b) univ) := marked_measurable σ.univ_mem
  refine ⟨?_, ?_⟩
  · refine (goodTree_mscGeneTree σ).measurable_comp
      (fun s hv => (TimedTree.mrcaHeightOf s hv {a, b}, hv {a}, hv {b})) fun s => ?_
    exact (TimedTree.measurable_mrcaHeightOf _ _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  · have h := marked_pair hab σ.univ_mem (mem_univ _) (mem_univ _)
    rw [populationTop, ite_eq_left rfl] at h
    rw [← root_heights σ a b (speciesHeight σ {a, b}), ← h,
      Measure.map_map heights_measurable hm]
    change _ = Measure.map _ (Measure.pi fun _ : Finset X => popLaw (Fintype.card X))
    rw [← measurePreserving_popSources.map_eq,
      Measure.map_map (heights_measurable.comp hm) measurePreserving_popSources.measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_mscGeneTree_spec σ] with ω hω
    have := cons_nonempty_of_speciesTree σ
    obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ ω
    have hroot : mscLineages σ ω univ = [mscGeneTree σ ω] := by
      rw [mscGeneTree, hT]
      rfl
    simp only [Function.comp_apply, marked, ofPopSources_popSources, hroot]
    exact (pair_restriction hab hω.1 (by simp [hω.2.1]) (by simp [hω.2.1])).symm

/-- The elapsed coalescent time beyond species divergence is exponential of rate one. -/
theorem pair_wait (σ : SpeciesTree X) {a b : X} (hab : a ≠ b) :
    MeasurePreserving (fun ω => (mscGeneTree σ ω).mrcaHeight {a, b} - speciesHeight σ {a, b})
      (mscSourcesLaw X) (expMeasure 1) := by
  let f := fun p : ℝ × ℝ × ℝ => p.1 - speciesHeight σ {a, b}
  have hm : Measurable f := measurable_fst.sub_const _
  have hp := pair_heights σ hab
  refine ⟨hm.comp hp.measurable, ?_⟩
  refine (Measure.map_map hm hp.measurable).symm.trans ?_
  rw [hp.map_eq, Measure.map_map hm (by fun_prop)]
  simp [f, Function.comp_def]

end PairLaw

/-- A match in state `a` receives weight `w a / π a`. -/
def agree (π w : α → ℝ) (a b : α) := if a = b then w a / π a else 0

/-- Sum the agreements within each side of the candidate split. -/
def weight (π w : α → ℝ) (a b c d : α) := agree π w a b + agree π w c d

omit [Fintype α] in
theorem symmetric (π w : α → ℝ) : IsQuartetSymmetric (weight π w) := by
  have comm (a b : α) : agree π w a b = agree π w b a := by
    by_cases h : a = b
    · rw [h]
    · simp [agree, h, Ne.symm h]
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> unfold weight
  · rw [comm a b]
  · rw [comm c d]
  · exact add_comm _ _

/-- Ordinary matches on the proposed split use only the observed states. -/
def plainWeight (a b c d : α) : ℝ :=
  (if a = b then 1 else 0) + (if c = d then 1 else 0)

omit [Fintype α] in
theorem weight_self (hπ : ∀ i, 0 < π i) : weight π π = plainWeight := by
  funext a b c d
  simp only [weight, agree, plainWeight, div_self (hπ a).ne', div_self (hπ c).ne']

omit [Fintype α] in
theorem weight_one (π : α → ℝ) (a b c d : α) :
    weight π (fun _ => 1) a b c d =
      (if a = b then 1 / π a else 0) + (if c = d then 1 / π c else 0) := rfl

/-- Expected agreement at divergence time `τ` from a common sampling date. -/
def mean (w : α → ℝ) (Q : Matrix α α ℝ) (rate τ : ℝ) :=
  ∫ t, wtrace w Q (2 * rate * (τ + t)) ∂expMeasure 1

/-- Inverse-frequency agreement gives the ordinary trace. -/
theorem mean_one (Q : Matrix α α ℝ) (rate τ : ℝ) :
    mean (fun _ => 1) Q rate τ =
      ∫ t, (transition Q (2 * rate * (τ + t))).trace ∂expMeasure 1 := by
  simp only [mean, wtrace, one_mul]
  rfl

private theorem measurable_trace {Ω : Type*} [MeasurableSpace Ω] {t : Ω → ℝ}
    (ht : Measurable t) (w : α → ℝ) (Q : Matrix α α ℝ) :
    Measurable fun z => wtrace w Q (t z) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul
    (measurable_transition_apply (Q := fun _ => Q) ht (fun _ _ => measurable_const) i i)

private theorem trace_integrable (hQ : IsRateMatrix Q) (hrate : 0 < rate) (hw : ∀ i, 0 < w i)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun t => wtrace w Q (2 * rate * (τ + t))) (expMeasure 1) := by
  refine Integrable.of_bound (measurable_trace (by fun_prop) w Q).aestronglyMeasurable
    (∑ i, w i) ?_
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  have hb := wtrace_bound hQ (t := 2 * rate * (τ + t)) (by positivity) hw
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

omit [DecidableEq α] in
private theorem off_diagonal (hQ : IsRateMatrix Q) (hne : Q ≠ 0) :
    ∃ i j, i ≠ j ∧ 0 < Q i j := by
  classical
  by_contra! h
  have hzero (i j : α) (hij : i ≠ j) : Q i j = 0 :=
    le_antisymm (h i j hij) (hQ.nonneg i j hij)
  apply hne
  ext i j
  by_cases hij : i = j
  · subst j
    have hr := hQ.row_sum i
    rw [sum_eq_single i (fun b _ hb => hzero i b hb.symm) (by simp)] at hr
    exact hr
  · exact hzero i j hij

/-- The weighted transition trace is strictly decreasing for each waiting time.
The trace bound gives integrability on the support of the exponential law. -/
theorem mean_strictAnti (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (hne : Q ≠ 0) (hrate : 0 < rate) (hw : ∀ i, 0 < w i) :
    StrictAntiOn (mean w Q rate) (Set.Ici 0) := by
  intro s hs t ht hst
  have hpos (u : ℝ) : 0 < wtrace w Q (2 * rate * (s + u)) -
      wtrace w Q (2 * rate * (t + u)) :=
    sub_pos.mpr (wtrace_strictAnti hπ hQ hrev (off_diagonal hQ hne) hw
      (mul_lt_mul_of_pos_left (add_lt_add_left hst u) (by positivity)))
  have hi := trace_integrable hQ hrate hw (Set.mem_Ici.mp hs)
  have hj := trace_integrable hQ hrate hw (Set.mem_Ici.mp ht)
  unfold mean
  rw [← sub_pos, ← integral_sub hi hj]
  refine (integral_pos_iff_support_of_nonneg (fun u => (hpos u).le) (hi.sub hj)).2 ?_
  exact (show 0 < expMeasure 1 Set.univ by simp).trans_le
    (measure_mono fun t _ => (hpos t).ne')

section Site

private theorem law_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : Finset (Finset W)} (hH : IsHierarchy H) {a b : W} (hab : a ≠ b)
    (hW : ∀ w, w = a ∨ w = b) (len : Finset W → ℝ) (hrev : IsReversible π Q)
    (y : W → α) :
    treePatternProb H len π Q y = π (y a) * transition Q (len {a} + len {b}) (y a) (y b) := by
  rw [Hudson.treePatternProb_two hH hab hW, siteLaw_transition_add, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [siteLaw_reversible hrev _ i (y a), mul_assoc]

private theorem length_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : Finset (Finset W)} (hH : IsHierarchy H) {a b : W} (hab : a ≠ b)
    (hW : ∀ w, w = a ∨ w = b) (len : Finset W → ℝ) :
    cons_pathLength H len {a, b} = len {a} + len {b} := by
  have hu : ∀ w : W, ({w} : Finset W) ≠ univ := by
    intro w h
    rcases hW w with rfl | rfl
    · exact hab (mem_singleton.1 (h ▸ mem_univ b)).symm
    · exact hab (mem_singleton.1 (h ▸ mem_univ a))
  have hf : (H.erase univ).filter (fun C => (C ∩ {a, b}).card = 1) = {{a}, {b}} := by
    ext C
    simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hCu, hC⟩, -⟩
      exact (Hudson.eq_of_mem_hierarchy_two hH hab hW hC).resolve_left hCu
    · rintro (rfl | rfl)
      · exact ⟨⟨hu a, hH.2.1 a⟩, by simp⟩
      · exact ⟨⟨hu b, hH.2.1 b⟩, by simp⟩
  rw [cons_pathLength, hf, sum_pair (fun h => hab (singleton_inj.1 h))]

/-- The pair of states at leaves `a, b` has joint mass `π i * P(d) i j`,
where `d` is their substitution distance. -/
theorem pair_marginal {H : Finset (Finset X)} (hH : IsHierarchy H) (len : Finset X → ℝ)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) {a b : X} (hab : a ≠ b)
    (f : α → α → ℝ) :
    ∑ x : X → α, treePatternProb H len π Q x * f (x a) (x b) =
      ∑ i, ∑ j, π i * transition Q (cons_pathLength H len {a, b}) i j * f i j := by
  let S : Finset X := {a, b}
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  let u : S := ⟨a, ha⟩
  let v : S := ⟨b, hb⟩
  have huv : u ≠ v := fun e => hab (congrArg Subtype.val e)
  have hs : S.Nonempty := ⟨a, ha⟩
  have hall : ∀ w : S, w = u ∨ w = v := by
    rintro ⟨w, hw⟩
    rcases mem_insert.1 hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (mem_singleton.1 hw))
  have hH' := hH.restrict S hs
  refine (cons_sum_restrict_site hH (len := len) hQ (stationary hQ hrev) S hs
    (fun y => f (y u) (y v))).trans ?_
  rw [← cons_pathLength_restrict S len ha hb hab, length_two hH' huv hall]
  simp_rw [law_two hH' huv hall _ hrev]
  rw [Fintype.sum_bijective (fun y : S → α => (y u, y v)) ?_ _
    (fun p : α × α => π p.1 * transition Q
      (restrictLen H len S {u} + restrictLen H len S {v}) p.1 p.2 * f p.1 p.2)
      (fun _ => rfl), Fintype.sum_prod_type]
  refine ⟨fun y y' h => funext fun w => ?_, fun t => ?_⟩
  · simp only [Prod.mk.injEq] at h
    rcases hall w with rfl | rfl
    · exact h.1
    · exact h.2
  · refine ⟨fun w => if w = u then t.1 else t.2, ?_⟩
    simp [huv.symm]

private theorem agree_trace (hπ : ∀ i, 0 < π i) (w : α → ℝ) (Q : Matrix α α ℝ) (t : ℝ) :
    ∑ i, ∑ j, π i * transition Q t i j * agree π w i j = wtrace w Q t := by
  refine sum_congr rfl fun i _ => ?_
  simp only [agree, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have := hπ i
  field_simp

/-- Conditional on a genealogy, agreement has expectation `∑ i, w i * P(d) i i`. -/
theorem conditional_agreement {H : Finset (Finset X)} (hH : IsHierarchy H)
    (len : Finset X → ℝ) (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (w : α → ℝ) {a b : X} (hab : a ≠ b) :
    ∑ x : X → α, treePatternProb H len π Q x * agree π w (x a) (x b) =
      wtrace w Q (cons_pathLength H len {a, b}) := by
  rw [pair_marginal hH len hQ hrev hab (agree π w)]
  exact agree_trace hπ w _ _

end Site

section Sample

private theorem path_length (σ : SpeciesTree X) {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ) (rate : ℝ) {a b : X} (hab : a ≠ b) :
    cons_pathLength T.tree.clusters (mscSuLength σ (fun _ _ => rate) T) {a, b} =
      rate * (2 * T.mrcaHeight {a, b} - T.height {a} - T.height {b}) := by
  have hlen := hT.sum_pair hab (by simp [hl]) (by simp [hl])
  rw [hl] at hlen
  rw [← hlen, mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [mscSuLength, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem rate_law (X : Type*) [Fintype X] [DecidableEq X] (hrate : 0 < rate) :
    IsRateLaw (X := X) (Measure.dirac ()) (fun _ _ _ => rate) :=
  ⟨inferInstance, fun _ => measurable_const, fun _ _ _ => hrate,
    fun _ _ _ _ => intervalIntegrable_const⟩

variable [MeasurableSpace α]

/-- The joint law of a coalescent genealogy and a column at substitution rate `rate`. -/
def law (σ : SpeciesTree X) (rate : ℝ) (π : α → ℝ) (Q : Matrix α α ℝ) :=
  Repeated.geneLaw σ (Measure.dirac ()) (fun _ _ _ => rate) π Q

theorem law_probability (σ : SpeciesTree X) (hrate : 0 < rate) (hπ : ∀ i, 0 < π i)
    (hnorm : ∑ i, π i = 1) (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) :
    IsProbabilityMeasure (law σ rate π Q) :=
  Repeated.geneLaw_probability (rate_law X hrate) hπ hnorm hQ hrev

variable [MeasurableSingletonClass α]

theorem finite_bound {β : Type*} [Fintype β] (f : β → ℝ) :
    ∃ B : ℝ, ∀ y, |f y| ≤ B :=
  ⟨∑ x, |f x|, fun y => single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _)
    (mem_univ y)⟩

omit [DecidableEq X] [DecidableEq α] in
theorem measurable_pair (a b : X) (f : α → α → ℝ) :
    Measurable (fun z : (MSCSources X × Unit) × (X → α) => f (z.2 a) (z.2 b)) :=
  (measurable_of_countable (fun y : X → α => f (y a) (y b))).comp measurable_snd

/-- The full pair law at a site, allowing unequal sampling heights. The exponential
wait enters the lengths of both paths below the common ancestor. -/
theorem pair_law (σ : SpeciesTree X) (hrate : 0 < rate)
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) {a b : X} (hab : a ≠ b)
    (f : α → α → ℝ) :
    ∫ z, f (z.2 a) (z.2 b) ∂law σ rate π Q =
      ∫ t, ∑ i, ∑ j, π i * transition Q (rate * (2 * (speciesHeight σ {a, b} + t)
        - speciesHeight σ {a} - speciesHeight σ {b})) i j * f i j ∂expMeasure 1 := by
  have hρ := rate_law X hrate
  have hm := siteMass_measurable (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => measurable_const) (fun _ _ => measurable_const)
  have hp := siteMass_prob (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => hπ) (fun _ => hnorm) (fun _ => hQ) (fun _ => hrev)
  obtain ⟨B, hB⟩ := finite_bound (fun y : α × α => f y.1 y.2)
  refine (cons_integral_bind_pattern hm (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)
    (measurable_pair a b f) (C := B) (fun z => hB (z.2 a, z.2 b))).trans ?_
  let F := fun p : ℝ × ℝ × ℝ => ∑ i, ∑ j, π i *
    transition Q (rate * (2 * p.1 - p.2.1 - p.2.2)) i j * f i j
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (measurable_transition_apply (Q := fun _ => Q)
      (by fun_prop) (fun _ _ => measurable_const) i j)).mul measurable_const
  have hm' : Measurable fun p => ∑ x, siteMass σ (fun _ : Unit => fun _ _ => rate)
      (fun _ => π) (fun _ => Q) p x * f (x a) (x b) :=
    Finset.measurable_sum _ fun x _ => (hm x).mul measurable_const
  rw [Measure.prod_dirac, integral_map measurable_prodMk_right.aemeasurable
    hm'.aestronglyMeasurable]
  have hh := pair_heights σ hab
  calc
    _ = ∫ ω, F ((mscGeneTree σ ω).mrcaHeight {a, b}, (mscGeneTree σ ω).height {a},
          (mscGeneTree σ ω).height {b}) ∂mscSourcesLaw X := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mscGeneTree_spec σ, cons_ae_mscGeneTree σ] with ω hω hc
      simp only [siteMass]
      rw [pair_marginal hc.1.1 _ hQ hrev hab, path_length σ hω.1 hω.2.1 _ hab]
    _ = _ := by
      rw [← integral_map hh.measurable.aemeasurable hF.aestronglyMeasurable,
        hh.map_eq, integral_map (by fun_prop) hF.aestronglyMeasurable]

/-- At a common sampling height `h` the expected agreement depends only on the
elapsed time to the species divergence. -/
theorem pair_mean (hclock : ∀ a, speciesHeight σ {a} = h) (hrate : 0 < rate)
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (w : α → ℝ) {a b : X} (hab : a ≠ b) :
    ∫ z, agree π w (z.2 a) (z.2 b) ∂law σ rate π Q =
      mean w Q rate (speciesHeight σ {a, b} - h) := by
  rw [pair_law σ hrate hπ hnorm hQ hrev hab, mean]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [agree_trace hπ w, hclock]
  ring_nf

end Sample

section Geometry

variable {a b c d : X} {A : Finset X}

theorem above_cherry (hA : A ∈ σ.clusters) (ha : a ∈ A) (hc : c ∉ A) :
    A ⊆ lca σ.clusters {a, c} := by
  have hsub := subset_lca σ.clusters ({a, c} : Finset X)
  have hL := σ.isHierarchy.lca_mem (insert_nonempty a {c})
  exact (σ.isHierarchy.subset_or_subset_of_mem hA hL ha (hsub (by simp))).resolve_right
    (fun h => hc (h (hsub (by simp))))

theorem cherry_heights (hA : A ∈ σ.clusters) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) :
    speciesHeight σ {a, b} < speciesHeight σ {a, c} ∧
    speciesHeight σ {a, c} = speciesHeight σ {b, c} := by
  have hL := above_cherry hA ha hc
  have hR := above_cherry hA hb hc
  have h₁ := subset_lca σ.clusters ({a, c} : Finset X)
  have h₂ := subset_lca σ.clusters ({b, c} : Finset X)
  have hab := insert_subset ha (singleton_subset_iff.mpr hb)
  constructor
  · rw [← speciesHeight_lca σ {a, c}]
    exact speciesHeight_lt σ (hab.trans hL) hA hab (fun h => hc (h (h₁ (by simp))))
  · apply le_antisymm
    · rw [← speciesHeight_lca σ {b, c}]
      exact speciesHeight_mono σ
        (insert_subset (hR ha) (singleton_subset_iff.mpr (h₂ (by simp))))
    · rw [← speciesHeight_lca σ {a, c}]
      exact speciesHeight_mono σ
        (insert_subset (hL hb) (singleton_subset_iff.mpr (h₁ (by simp))))

theorem triple_heights (σ : SpeciesTree X) (a c d : X) :
    speciesHeight σ {c, d} ≤ speciesHeight σ {a, c} ∨
    speciesHeight σ {c, d} ≤ speciesHeight σ {a, d} := by
  have hL := σ.isHierarchy.lca_mem (insert_nonempty a {c})
  have hR := σ.isHierarchy.lca_mem (insert_nonempty a {d})
  have hl := subset_lca σ.clusters ({a, c} : Finset X)
  have hr := subset_lca σ.clusters ({a, d} : Finset X)
  rcases σ.isHierarchy.subset_or_subset_of_mem hL hR (hl (mem_insert_self _ _))
    (hr (mem_insert_self _ _)) with h | h
  · right
    rw [← speciesHeight_lca σ {a, d}]
    exact speciesHeight_mono σ (insert_subset (h (hl (by simp)))
      (singleton_subset_iff.mpr (hr (by simp))))
  · left
    rw [← speciesHeight_lca σ {a, c}]
    exact speciesHeight_mono σ (insert_subset (hl (by simp))
      (singleton_subset_iff.mpr (h (hr (by simp)))))

/-- A cherry of the restricted rooted tree suffices for the comparison. The
opposite leaves may form a cherry or meet the ancestral lineage successively. -/
theorem cherry_comparison (hclock : ∀ x, speciesHeight σ {x} = h)
    {F : ℝ → ℝ} (hF : StrictAntiOn F (Set.Ici 0)) (hA : A ∈ σ.clusters)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) :
    let m := fun x y => F (speciesHeight σ {x, y} - h)
    m a c + m b d < m a b + m c d ∧ m a c + m b d = m a d + m b c := by
  have hmem (x y : X) : speciesHeight σ {x, y} - h ∈ Set.Ici 0 := by
    rw [Set.mem_Ici, sub_nonneg, ← hclock x]
    exact speciesHeight_mono σ (singleton_subset_iff.mpr (mem_insert_self _ _))
  obtain ⟨hac, hbc⟩ := cherry_heights hA ha hb hc
  obtain ⟨had, hbd⟩ := cherry_heights hA ha hb hd
  dsimp only
  rw [← hbc, ← hbd]
  refine ⟨?_, add_comm _ _⟩
  rcases triple_heights σ a c d with hcd | hcd
  · rw [add_comm (F (speciesHeight σ {a, c} - h))]
    exact add_lt_add_of_lt_of_le (hF (hmem a b) (hmem a d) (sub_lt_sub_right had _))
      (hF.antitoneOn (hmem c d) (hmem a c) (sub_le_sub_right hcd _))
  · exact add_lt_add_of_lt_of_le (hF (hmem a b) (hmem a c) (sub_lt_sub_right hac _))
      (hF.antitoneOn (hmem c d) (hmem a d) (sub_le_sub_right hcd _))

theorem induced_cherry {e : Fin 4 ↪ X} {S : QuartetSpeciesTree}
    (hS : S.IsInducedBy σ e) :
    ∃ A ∈ σ.clusters, e 0 ∈ A ∧ e 1 ∈ A ∧ e 2 ∉ A ∧ e 3 ∉ A := by
  have h : ({0, 1} : Finset (Fin 4)) ∈ S.clusters := by
    cases S <;> simp [QuartetSpeciesTree.clusters]
  obtain ⟨_, A, hA, he⟩ := (hS.mem_clusters _).mp h
  have htr : quartetTrace e A = {0, 1} :=
    Finset.map_injective e ((map_quartetTrace e A).trans he)
  have mem (i : Fin 4) : e i ∈ A ↔ i ∈ ({0, 1} : Finset (Fin 4)) := by
    rw [← htr]
    simp [quartetTrace]
  exact ⟨A, hA, (mem 0).mpr (by decide), (mem 1).mpr (by decide),
    fun hc => absurd ((mem 2).mp hc) (by decide), fun hd => absurd ((mem 3).mp hd) (by decide)⟩

end Geometry

section Recovery

variable [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem column_integrable [IsProbabilityMeasure (law σ rate π Q)] (f : (X → α) → ℝ) :
    Integrable (fun z => f z.2) (law σ rate π Q) := by
  obtain ⟨B, hB⟩ := finite_bound f
  refine Integrable.of_bound ((measurable_of_countable f).comp measurable_snd).aestronglyMeasurable
    B (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact hB _

/-- Population score of an arbitrary quartet, including the crossed resolutions. -/
theorem quartet_mean (hclock : ∀ a, speciesHeight σ {a} = h) (hrate : 0 < rate)
    (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (w : α → ℝ) (e : Fin 4 ↪ X)
    {q : QuartetTree (Fin 4)} {i j k l : Fin 4}
    (hq : q.val = {{i, j}, {k, l}}) (hd : [i, j, k, l].Nodup) :
    ∫ z, quartetWeight (weight π w) (q.map e.injective) z.2 ∂law σ rate π Q =
      mean w Q rate (speciesHeight σ {e i, e j} - h) +
      mean w Q rate (speciesHeight σ {e k, e l} - h) := by
  have := law_probability σ hrate hπ hnorm hQ hrev
  have hdist := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  have hij : e i ≠ e j := e.injective.ne hdist.1.1
  have hkl : e k ≠ e l := e.injective.ne hdist.2.2.1
  simp_rw [cons_quartetWeight_map (symmetric π w) e hq hd, weight]
  rw [integral_add (column_integrable (fun x => agree π w (x (e i)) (x (e j))))
    (column_integrable (fun x => agree π w (x (e k)) (x (e l)))),
    pair_mean hclock hrate hπ hnorm hQ hrev w hij,
    pair_mean hclock hrate hπ hnorm hQ hrev w hkl]

/-- Under a strict clock the displayed split beats the crossed splits in expectation.
The crossed splits have equal expected scores. -/
theorem quartet_comparison (hclock : ∀ a, speciesHeight σ {a} = h)
    (hrate : 0 < rate) (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) (hw : ∀ i, 0 < w i)
    {e : Fin 4 ↪ X} {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) :
    let score := fun q : QuartetTree (Fin 4) =>
      ∫ z, quartetWeight (weight π w) (q.map e.injective) z.2 ∂law σ rate π Q
    score quartetACBD < score quartetABCD ∧ score quartetACBD = score quartetADBC := by
  obtain ⟨A, hA, ha, hb, hc, hd⟩ := induced_cherry hS
  dsimp only
  rw [quartet_mean hclock hrate hπ hnorm hQ hrev w e quartetACBD_val (by decide),
    quartet_mean hclock hrate hπ hnorm hQ hrev w e quartetABCD_val (by decide),
    quartet_mean hclock hrate hπ hnorm hQ hrev w e quartetADBC_val (by decide)]
  exact cherry_comparison hclock (mean_strictAnti hπ hQ hrev hne hrate hw) hA ha hb hc hd

/-- Every displayed quartet has a positive expected margin over each alternative. -/
theorem fullGap (hσ : σ.IsBinary) (hclock : ∀ a, speciesHeight σ {a} = h)
    (hrate : 0 < rate) (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) (hw : ∀ i, 0 < w i)
    {q r : QuartetTree X} (hq : Displays (unroot σ.clusters) q) (hr : r ∈ q.alternatives) :
    ∫ z, quartetWeight (weight π w) r z.2 ∂law σ rate π Q <
      ∫ z, quartetWeight (weight π w) q z.2 ∂law σ rate π Q := by
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hq
  have hgap := quartet_comparison hclock hrate hπ hnorm hQ hrev hne hw hS
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hgap.1
  · exact hgap.2.symm.trans_lt hgap.1

/-- On each displayed quartet the empirical mean margin converges almost surely
to a strictly positive constant. -/
theorem margin_strong_law (hσ : σ.IsBinary) (hclock : ∀ a, speciesHeight σ {a} = h)
    (hrate : 0 < rate) (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) (hw : ∀ i, 0 < w i)
    {q r : QuartetTree X} (hq : Displays (unroot σ.clusters) q) (hr : r ∈ q.alternatives) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => law σ rate π Q),
        Tendsto (fun n : ℕ => (∑ i ∈ range n,
          (quartetWeight (weight π w) q (z i).2 - quartetWeight (weight π w) r (z i).2)) / n)
          atTop (nhds δ) := by
  have := law_probability σ hrate hπ hnorm hQ hrev
  let f := fun x => quartetWeight (weight π w) q x - quartetWeight (weight π w) r x
  refine ⟨∫ z, f z.2 ∂law σ rate π Q, ?_, iid_average
    ((measurable_of_countable f).comp measurable_snd) (column_integrable f)⟩
  unfold f
  rw [integral_sub (column_integrable (quartetWeight (weight π w) q))
    (column_integrable (quartetWeight (weight π w) r))]
  exact sub_pos.mpr (fullGap hσ hclock hrate hπ hnorm hQ hrev hne hw hq hr)

/-- For independent loci, the sum of the column scores eventually has the unrooted
species tree as its unique maximizer almost surely. -/
theorem consistent (hσ : σ.IsBinary) (hclock : ∀ a, speciesHeight σ {a} = h)
    (hrate : 0 < rate) (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) (hw : ∀ i, 0 < w i) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => law σ rate π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fun q => quartetWeight (weight π w) q (z i).2) T)
        (unroot σ.clusters) := by
  have := law_probability σ hrate hπ hnorm hQ hrev
  exact iid_consistency (μ := law σ rate π Q)
    (w := fun z q => quartetWeight (weight π w) q z.2) hσ
    (fun q => (measurable_of_countable (quartetWeight (weight π w) q)).comp measurable_snd)
    (fun q => column_integrable (quartetWeight (weight π w) q))
    (fun _ _ => fullGap hσ hclock hrate hπ hnorm hQ hrev hne hw)

/-- Counting ordinary matches on each side is strongly consistent without supplying
the substitution parameters to the scoring rule. Paper `eq:clock`. -/
theorem consistent_plain (hσ : σ.IsBinary) (hclock : ∀ a, speciesHeight σ {a} = h)
    (hrate : 0 < rate) (hπ : ∀ i, 0 < π i) (hnorm : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => law σ rate π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fun q => quartetWeight plainWeight q (z i).2) T)
        (unroot σ.clusters) := by
  rw [← weight_self hπ]
  exact consistent hσ hclock hrate hπ hnorm hQ hrev hne hπ

end Recovery

end CasterGTR.ExactClock
