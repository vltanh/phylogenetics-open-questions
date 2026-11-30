import TimeConsistentEnumeration.Gadget
import TimeConsistentEnumeration.EventDefs

set_option maxRecDepth 2048
set_option maxHeartbeats 1800000

namespace TimeConsistentEnumeration
namespace EventGraph

variable {V L S P : Type*} [DecidableEq L]

theorem informative_attach (g : Gene V L) {a b c : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Triple L) :
    informative (attach g a b c) q ↔ informative g q ∨ q = ({a,b},c) := by
  classical
  have hpair : ({b, a} : Finset L) = {a, b} := Finset.pair_comm _ _
  simp [informative, attach, across, hab, hac, hbc, Ne.symm hab,
    Ne.symm hac, Ne.symm hbc, hpair]
  exact or_right_comm

theorem actualEmbedding_injective :
    Function.Injective (actualEmbedding : Option (V ⊕ S) → _) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => cases y <;> simp [actualEmbedding] at h
  | some x =>
    cases y with
    | none => cases x <;> simp [actualEmbedding] at h
    | some y => cases x <;> cases y <;> simp_all [actualEmbedding]

theorem old_location (g : Gene V L) (lca : Finset L → S)
    (a b c : L) (u : V) :
    location (attach g a b c) lca attachedGene attachedSpecies (.inl u) =
      some (location g lca Sum.inl Sum.inr u) := by
  by_cases h : timed (g.kind u) = true <;>
    simp [location, attach, attachedGene, attachedSpecies, h]

theorem old_localArcs (g : Gene V L) (lca : Finset L → S)
    (a b c : L) (u : V) :
    localArcs (attach g a b c) lca attachedGene attachedSpecies (.inl u) =
      (localArcs g lca Sum.inl Sum.inr u).map
        (fun e => (some e.1, some e.2)) := by
  by_cases h : timed (g.kind u) = true <;>
    simp [localArcs, attach, attachedGene, attachedSpecies,
      location, h, Function.comp_def, List.map_append, apply_ite]

theorem attachGraph_iff {W : Type*} (R H : W → W → Prop) (J : W → Prop)
    (x y : Option W) :
    AttachGraph R H J x y ↔
      (∃ u v, x = some u ∧ y = some v ∧ (R u v ∨ H u v)) ∨
      (∃ v, x = none ∧ y = some v ∧ J v) := by
  constructor
  · intro h
    cases h with
    | old h => exact Or.inl ⟨_,_,rfl,rfl,Or.inl h⟩
    | shortcut h => exact Or.inl ⟨_,_,rfl,rfl,Or.inr h⟩
    | source h => exact Or.inr ⟨_,rfl,rfl,h⟩
  · rintro (⟨u,v,rfl,rfl,h⟩ | ⟨v,rfl,rfl,h⟩)
    · rcases h with h | h
      · exact .old h
      · exact .shortcut h
    · exact .source h


omit [DecidableEq L] in
private theorem map_location {W : Type*} (g : Gene V L) (lca : Finset L → S)
    (gene : V → P) (species : S → P) (f : P → W) (u : V) :
    location g lca (f ∘ gene) (f ∘ species) u = f (location g lca gene species u) := by
  unfold location
  split <;> rfl

omit [DecidableEq L] in
private theorem map_localArcs {W : Type*} (g : Gene V L) (lca : Finset L → S)
    (gene : V → P) (species : S → P) (f : P → W) (u : V) :
    localArcs g lca (f ∘ gene) (f ∘ species) u =
      (localArcs g lca gene species u).map (Prod.map f f) := by
  by_cases h : timed (g.kind u) = true <;>
    simp [localArcs, h, map_location, List.map_append, List.map_map,
      Prod.map_apply, Function.comp_apply]

private theorem map_transferArcs {W : Type*} (g : Gene V L) (lca : Finset L → S)
    (gene : V → P) (species : S → P) (f : P → W) :
    transferArcs g lca (f ∘ gene) (f ∘ species) =
      (transferArcs g lca gene species).map (Prod.map f f) := by
  simp [transferArcs, List.map_map, Function.comp_def, Prod.map_apply]

private theorem mem_map_pair {W : Type*} (f : P → W) (es : List (P × P))
    (x y : W) : (x,y) ∈ es.map (Prod.map f f) ↔
      ∃ u v, x = f u ∧ y = f v ∧ (u,v) ∈ es := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩, h, heq⟩
    exact ⟨u,v,(congrArg Prod.fst heq).symm,(congrArg Prod.snd heq).symm,h⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    exact ⟨(u,v),h,rfl⟩

private theorem auxiliary_map_copy {W : Type*} (g : Gene V L) (lca : Finset L → S)
    (ancestor : S → S → Prop) (gene : V → P) (species : S → P) (f : P → W) :
    auxiliary g lca ancestor (f ∘ gene) (f ∘ species) =
      GraphCopy f (auxiliary g lca ancestor gene species) := by
  funext x y
  apply propext
  have hlist : g.vertices.flatMap (localArcs g lca (f ∘ gene) (f ∘ species)) =
      (g.vertices.flatMap (localArcs g lca gene species)).map (Prod.map f f) := by
    rw [List.map_flatMap]
    exact congrArg (fun arcs => g.vertices.flatMap arcs) (funext (map_localArcs g lca gene species f))
  simp only [GraphCopy, auxiliary, hlist, map_transferArcs, mem_map_pair, Function.comp_apply]
  constructor
  · rintro (⟨u,v,hx,hy,h⟩ | ⟨u,v,hx,hy,h⟩ | ⟨u,v,h,hx,hy⟩)
    · exact ⟨u,v,hx,hy,Or.inl h⟩
    · exact ⟨u,v,hx,hy,Or.inr (Or.inl h)⟩
    · exact ⟨species u,species v,hx,hy,Or.inr (Or.inr ⟨u,v,h,rfl,rfl⟩)⟩
  · rintro ⟨u,v,rfl,rfl,h | h | ⟨a,b,h,rfl,rfl⟩⟩
    · exact Or.inl ⟨u,v,rfl,rfl,h⟩
    · exact Or.inr (Or.inl ⟨u,v,rfl,rfl,h⟩)
    · exact Or.inr (Or.inr ⟨a,b,h,rfl,rfl⟩)

private theorem attached_local_list (g : Gene V L) (lca : Finset L → S) (a b c : L) :
    (attach g a b c).vertices.flatMap
      (localArcs (attach g a b c) lca attachedGene attachedSpecies) =
      (g.vertices.flatMap (localArcs g lca Sum.inl Sum.inr)).map (Prod.map some some) ++
      [(none, some (location g lca Sum.inl Sum.inr g.root)),
       (none, some (.inr (lca {a,b,c}))),
       (none, some (.inr (lca (g.below g.root ∪ {a,b,c})))),
       (some (.inr (lca {a,b,c})), some (.inr (lca {a,b}))),
       (some (.inr (lca {a,b,c})), some (.inr (lca {c}))),
       (some (.inr (lca {a,b})), some (.inr (lca {a}))),
       (some (.inr (lca {a,b})), some (.inr (lca {b})))] := by
  change (g.vertices.map Sum.inl ++ _).flatMap _ = _
  rw [List.flatMap_append, List.flatMap_map, List.map_flatMap]
  have hmap : (Prod.map some some : (V ⊕ S) × (V ⊕ S) → _) =
      (fun e => (some e.1, some e.2)) := by
    funext e
    cases e
    rfl
  simp only [old_localArcs, hmap]
  rw [← old_location g lca a b c g.root]
  rfl

private theorem attached_transfer_list (g : Gene V L) (lca : Finset L → S) (a b c : L) :
    transferArcs (attach g a b c) lca attachedGene attachedSpecies =
      (transferArcs g lca Sum.inl Sum.inr).map (Prod.map some some) := by
  simp [transferArcs, attach, List.map_map, Function.comp_def, attachedGene, attachedSpecies,
    Prod.map_apply]

/-- Exact A1--A4 calculation, including the new duplication's A3 arc. -/
theorem auxiliary_attach (g : Gene V L) (lca : Finset L → S)
    (ancestor : S → S → Prop) (a b c : L) (x y : Option (V ⊕ S)) :
    auxiliary (attach g a b c) lca ancestor attachedGene attachedSpecies x y ↔
      AttachGraph (auxiliary g lca ancestor Sum.inl Sum.inr)
        (extraArcs lca a b c) (rootTargets g lca a b c) x y := by
  rw [attachGraph_iff]
  simp only [auxiliary, attached_local_list, attached_transfer_list, List.mem_append, mem_map_pair]
  cases x <;> cases y <;>
    simp [attachedSpecies, extraArcs, TripleArcs, rootTargets, eq_comm]
  exact or_right_comm

/-- The full auxiliary graph adds only the five isolated gadget vertices. -/
theorem auxiliary_actual_copy (g : Gene V L) (lca : Finset L → S)
    (ancestor : S → S → Prop) (a b c : L) :
    auxiliary (attach g a b c) lca ancestor Sum.inl Sum.inr =
      GraphCopy actualEmbedding
        (auxiliary (attach g a b c) lca ancestor attachedGene attachedSpecies) := by
  rw [← auxiliary_map_copy]
  let g' := attach g a b c
  change auxiliary g' lca ancestor Sum.inl Sum.inr =
    auxiliary g' lca ancestor (actualEmbedding ∘ attachedGene) Sum.inr
  have hloc (u : V ⊕ GadgetVertex) : location g' lca Sum.inl Sum.inr u =
      location g' lca (actualEmbedding ∘ attachedGene) Sum.inr u := by
    unfold location
    split
    · cases u with
      | inl u => rfl
      | inr u => cases u <;> first | rfl | contradiction
    · rfl
  have hlocal (u : V ⊕ GadgetVertex) : localArcs g' lca Sum.inl Sum.inr u =
      localArcs g' lca (actualEmbedding ∘ attachedGene) Sum.inr u := by
    unfold localArcs
    simp only [hloc]
    split
    · cases u with
      | inl u => rfl
      | inr u => cases u <;> first | rfl | contradiction
    · rfl
  have htransfer : transferArcs g' lca Sum.inl Sum.inr =
      transferArcs g' lca (actualEmbedding ∘ attachedGene) Sum.inr := by
    simp [g', transferArcs, attach, List.map_map, Function.comp_def, attachedGene, actualEmbedding]
  funext x y
  simp only [auxiliary, funext hlocal, htransfer]

/-- For the actual event-graph calculation, attaching the gadget preserves
acyclicity whenever its four LCA arcs are species-ancestral. -/
theorem auxiliary_attach_acyclic (g : Gene V L) (lca : Finset L → S)
    (ancestor : S → S → Prop) (a b c : L)
    (hpaths : ancestor (lca {a,b,c}) (lca {a,b}) ∧
      ancestor (lca {a,b,c}) (lca {c}) ∧
      ancestor (lca {a,b}) (lca {a}) ∧
      ancestor (lca {a,b}) (lca {b})) :
    Acyclic (auxiliary (attach g a b c) lca ancestor attachedGene attachedSpecies) ↔
      Acyclic (auxiliary g lca ancestor Sum.inl Sum.inr) := by
  have heq : auxiliary (attach g a b c) lca ancestor attachedGene attachedSpecies =
      AttachGraph (auxiliary g lca ancestor Sum.inl Sum.inr)
        (extraArcs lca a b c) (rootTargets g lca a b c) := by
    funext x y
    exact propext (auxiliary_attach g lca ancestor a b c x y)
  rw [heq]
  apply attach_acyclic_iff
  apply triple_arcs_are_shortcuts
  · exact Relation.TransGen.single (Or.inr (Or.inr ⟨_,_,hpaths.1,rfl,rfl⟩))
  · exact Relation.TransGen.single (Or.inr (Or.inr ⟨_,_,hpaths.2.1,rfl,rfl⟩))
  · exact Relation.TransGen.single (Or.inr (Or.inr ⟨_,_,hpaths.2.2.1,rfl,rfl⟩))
  · exact Relation.TransGen.single (Or.inr (Or.inr ⟨_,_,hpaths.2.2.2,rfl,rfl⟩))

/-- Exact conditioning in the concrete event-labelled gene model. The
ancestral-path fact is derived, not supplied as a biological assumption. -/
theorem concrete_conditioning [SemilatticeInf S] (g : Gene V L)
    (s : SpeciesLCA L S) {a b c : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    attachedTimeConsistent g s a b c ↔
      timeConsistent g s ∧ displays s ({a,b},c) := by
  have hpaths : displays s ({a,b},c) →
      s.lca {a,b,c} < s.lca {a,b} ∧
      s.lca {a,b,c} < s.lca {c} ∧
      s.lca {a,b} < s.lca {a} ∧
      s.lca {a,b} < s.lca {b} := by
    intro hd
    have hdisplay : (s.leaf a ⊓ s.leaf b) ⊓ s.leaf c < s.leaf a ⊓ s.leaf b := by
      have hset : insert c ({a,b} : Finset L) = {a,b,c} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      simpa only [displays, hset, s.triple, s.pair] using hd
    have hne : s.leaf a ≠ s.leaf b := fun h => hab (s.leaf_injective h)
    have hca : s.leaf c ≠ s.leaf a := fun h => hac (s.leaf_injective h).symm
    have hp := pair_lca_strict (s.leaf_maximal a) (s.leaf_maximal b) hne
    have hc := triple_lca_outgroup_strict (b := s.leaf b) (s.leaf_maximal c) hca
    simpa [s.singleton, s.pair, s.triple] using
      (show (s.leaf a ⊓ s.leaf b) ⊓ s.leaf c < s.leaf a ⊓ s.leaf b ∧
        (s.leaf a ⊓ s.leaf b) ⊓ s.leaf c < s.leaf c ∧
        s.leaf a ⊓ s.leaf b < s.leaf a ∧ s.leaf a ⊓ s.leaf b < s.leaf b from
        ⟨hdisplay,hc,hp.1,hp.2⟩)
  constructor
  · rintro ⟨hr,ha⟩
    have hq : displays s ({a,b},c) :=
      hr _ ((informative_attach g hab hac hbc _).mpr (Or.inr rfl))
    refine ⟨⟨?_,(auxiliary_attach_acyclic g s.lca (· < ·) a b c (hpaths hq)).mp ha⟩,hq⟩
    intro q hqg
    exact hr q ((informative_attach g hab hac hbc q).mpr (Or.inl hqg))
  · rintro ⟨⟨hr,ha⟩,hq⟩
    refine ⟨?_,(auxiliary_attach_acyclic g s.lca (· < ·) a b c (hpaths hq)).mpr ha⟩
    intro q hqa
    rcases (informative_attach g hab hac hbc q).mp hqa with hqg | heq
    · exact hr q hqg
    · simpa [heq] using hq

/-- The same conditioning statement on the full original auxiliary-graph
vertex universe, rather than its copy with isolated vertices removed. -/
theorem actual_conditioning [SemilatticeInf S] (g : Gene V L)
    (s : SpeciesLCA L S) {a b c : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    timeConsistent (attach g a b c) s ↔
      timeConsistent g s ∧ displays s ({a,b},c) := by
  have hacyc :
      Acyclic (auxiliary (attach g a b c) s.lca (· < ·) Sum.inl Sum.inr) ↔
      Acyclic (auxiliary (attach g a b c) s.lca (· < ·)
        attachedGene attachedSpecies) := by
    rw [auxiliary_actual_copy]
    exact graphCopy_acyclic_iff actualEmbedding_injective
  have heq : timeConsistent (attach g a b c) s ↔ attachedTimeConsistent g s a b c := by
    exact and_congr Iff.rfl hacyc
  exact heq.trans (concrete_conditioning g s hab hac hbc)

/-- Arbitrarily many positive species-triple constraints, in the actual
event-labelled auxiliary model. This is the extension-oracle reduction. -/
theorem many_conditioning [SemilatticeInf S] (g : PackedGene L)
    (s : SpeciesLCA L S) (qs : List (Query L)) :
    timeConsistent (attachMany g qs).data s ↔
      timeConsistent g.data s ∧ ∀ q ∈ qs, displays s q.triple := by
  induction qs generalizing g with
  | nil => simp [attachMany]
  | cons q qs ih =>
    rw [attachMany, ih]
    have h := actual_conditioning g.data s q.ab q.ac q.bc
    simpa [attachOne, Query.triple, and_assoc] using
      (and_congr h (Iff.refl (∀ r ∈ qs, displays s r.triple)))

/-- The decision problem queried by the enumerator is precisely ordinary
GTC on the augmented gene tree, with no extra species-tree constraints. -/
theorem extension_iff {I : Type*} {Nodes : I → Type*}
    [∀ i, SemilatticeInf (Nodes i)] (g : PackedGene L)
    (species : (i : I) → SpeciesLCA L (Nodes i))
    (binary : I → Prop) (qs : List (Query L)) :
    (∃ i, binary i ∧ timeConsistent (attachMany g qs).data (species i)) ↔
      ∃ i, binary i ∧ timeConsistent g.data (species i) ∧
        ∀ q ∈ qs, displays (species i) q.triple := by
  constructor
  · rintro ⟨i,hi,ht⟩
    exact ⟨i,hi,(many_conditioning g (species i) qs).mp ht⟩
  · rintro ⟨i,hi,ht⟩
    exact ⟨i,hi,(many_conditioning g (species i) qs).mpr ht⟩

end EventGraph
end TimeConsistentEnumeration
