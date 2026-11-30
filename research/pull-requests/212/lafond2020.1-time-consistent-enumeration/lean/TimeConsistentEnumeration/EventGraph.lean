import TimeConsistentEnumeration.Gadget
import TimeConsistentEnumeration.EventDefs

namespace TimeConsistentEnumeration
namespace EventGraph

variable {V L S P : Type*} [DecidableEq L]

theorem informative_attach (g : Gene V L) {a b c : L}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Triple L) :
    informative (attach g a b c) q ↔ informative g q ∨ q = ({a,b},c) := by
  classical
  simp [informative, attach, across, hab, hac, hbc, Ne.symm hab,
    Ne.symm hac, Ne.symm hbc, Finset.pair_comm, or_assoc, or_left_comm, or_comm]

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
    simp [localArcs, attach, old_location, attachedGene, attachedSpecies,
      location, h, Function.comp_def, List.map_append]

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

/-- Exact A1--A4 calculation, including the new duplication's A3 arc. -/
theorem auxiliary_attach (g : Gene V L) (lca : Finset L → S)
    (ancestor : S → S → Prop) (a b c : L) (x y : Option (V ⊕ S)) :
    auxiliary (attach g a b c) lca ancestor attachedGene attachedSpecies x y ↔
      AttachGraph (auxiliary g lca ancestor Sum.inl Sum.inr)
        (extraArcs lca a b c) (rootTargets g lca a b c) x y := by
  classical
  rw [attachGraph_iff]
  cases x <;> cases y <;>
    simp [auxiliary, attach, localArcs, transferArcs, location, timed,
      attachedGene, attachedSpecies, extraArcs, TripleArcs, rootTargets,
      List.mem_flatMap, List.mem_map, or_assoc, or_left_comm, or_comm,
      and_assoc, and_left_comm, and_comm, apply_ite]

/-- The reduced auxiliary graph is the original A1--A4 graph with exactly
five isolated gene vertices omitted. No quotient of active nodes is taken. -/
theorem auxiliary_actual_copy (g : Gene V L) (lca : Finset L → S)
    (ancestor : S → S → Prop) (a b c : L) :
    auxiliary (attach g a b c) lca ancestor Sum.inl Sum.inr =
      GraphCopy actualEmbedding
        (auxiliary (attach g a b c) lca ancestor attachedGene attachedSpecies) := by
  classical
  funext x y
  apply propext
  cases x with
  | inl x =>
    cases x with
    | inl u =>
      cases y with
      | inl y => cases y with
        | inl v =>
          simp [auxiliary, GraphCopy, attach, localArcs, transferArcs,
            location, timed, actualEmbedding, attachedGene, attachedSpecies,
            List.mem_flatMap, List.mem_map, Option.exists, Sum.exists, apply_ite]
        | inr v =>
          cases v <;> simp [auxiliary, GraphCopy, attach, localArcs,
            transferArcs, location, timed, actualEmbedding, attachedGene,
            attachedSpecies, List.mem_flatMap, List.mem_map, Option.exists, Sum.exists, apply_ite]
      | inr v =>
        simp [auxiliary, GraphCopy, attach, localArcs, transferArcs,
          location, timed, actualEmbedding, attachedGene, attachedSpecies,
          List.mem_flatMap, List.mem_map, Option.exists, Sum.exists, apply_ite]
    | inr u =>
      cases u <;> cases y <;>
        simp [auxiliary, GraphCopy, attach, localArcs, transferArcs,
          location, timed, actualEmbedding, attachedGene, attachedSpecies,
          List.mem_flatMap, List.mem_map, Option.exists, Sum.exists, apply_ite]
  | inr u =>
    cases y with
    | inl y => cases y <;>
      simp [auxiliary, GraphCopy, attach, localArcs, transferArcs,
        location, timed, actualEmbedding, attachedGene, attachedSpecies,
        List.mem_flatMap, List.mem_map, Option.exists, Sum.exists, apply_ite]
    | inr v =>
      simp [auxiliary, GraphCopy, attach, localArcs, transferArcs,
        location, timed, actualEmbedding, attachedGene, attachedSpecies,
        List.mem_flatMap, List.mem_map, Option.exists, Sum.exists, apply_ite]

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
