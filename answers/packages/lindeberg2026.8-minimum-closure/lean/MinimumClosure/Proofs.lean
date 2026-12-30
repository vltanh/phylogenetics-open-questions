module

public import MinimumClosure.Model

set_option autoImplicit false

@[expose] public section

namespace MinimumClosureDraft.Proofs

open Finset

private theorem canonical_trans {Vertex : Type*} (edges : Vertex → Vertex → Prop)
    {a b c : Symbol Vertex} (hab : Canonical edges a b) (hbc : Canonical edges b c) :
    Canonical edges a c := by
  cases b with
  | singleton b =>
    cases a with
    | singleton a =>
      change a = b at hab
      simpa [hab] using hbc
    | anchored a => exact False.elim hab
  | anchored b =>
    cases c with
    | singleton c => exact False.elim hbc
    | anchored c =>
      rcases hbc with ⟨hb, hc, path⟩
      cases a with
      | singleton a =>
        cases a with
        | none => exact hc
        | some a =>
          exact ⟨hab.1, hc, hab.2.2.trans path⟩
      | anchored a =>
        exact ⟨hab.1, hc, hab.2.2.trans path⟩

private theorem canon_singleton_of_witness {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop) {seen target : Symbol Vertex} {leaf : Option Vertex}
    (hr : Canonical edges seen target) (hm : leaf ∈ Leaves seen) :
    Canonical edges (.singleton leaf) target := by
  cases seen with
  | singleton a =>
    have eq : leaf = a := Finset.mem_singleton.mp hm
    simpa [eq] using hr
  | anchored a =>
    cases target with
    | singleton b => exact False.elim hr
    | anchored b =>
      change leaf ∈ ({none, some a} : Finset (Option Vertex)) at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hr.2.1
      · exact hr

theorem canonical_contains_input {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop) :
    Candidate edges (Canonical edges) := by
  refine ⟨?_, fun {_ _ _} h₁ h₂ => canonical_trans edges h₁ h₂, ?_, ?_⟩
  · intro s hs
    cases s with
    | singleton _ => rfl
    | anchored _ => exact ⟨hs, hs, Relation.ReflTransGen.refl⟩
  · intro source target _ witnesses
    cases source with
    | singleton a =>
      obtain ⟨seen, hr, hm⟩ := witnesses a (by simp [Leaves])
      exact canon_singleton_of_witness edges hr hm
    | anchored i =>
      obtain ⟨seen, hr, hm⟩ := witnesses (some i) (by simp [Leaves])
      have someLeaf := canon_singleton_of_witness edges hr hm
      cases target with
      | anchored j => exact someLeaf
      | singleton b =>
        obtain ⟨seen, hr, hm⟩ := witnesses none (by simp [Leaves])
        have anchorLeaf := canon_singleton_of_witness edges hr hm
        change some i = b at someLeaf
        change none = b at anchorLeaf
        have impossible : (none : Option Vertex) = some i := anchorLeaf.trans someLeaf.symm
        cases impossible
  · intro a b h
    cases a <;> cases b
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact ⟨Or.inl ⟨_, h⟩, Or.inr ⟨_, h⟩, Relation.ReflTransGen.single h⟩

theorem anchored_path_in_every_candidate {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop)
    (relation : Symbol Vertex → Symbol Vertex → Prop)
    (admissible : Candidate edges relation)
    (i j : Vertex) (defined : Incident edges i) (path : Reach edges i j) :
    relation (.anchored i) (.anchored j) := by
  induction path with
  | refl => exact admissible.1 _ defined
  | tail _ edge ih => exact admissible.2.1 ih (admissible.2.2.2 _ _ edge)

private theorem candidate_singleton_under {Vertex : Type*} [DecidableEq Vertex]
    {edges : Vertex → Vertex → Prop} {relation : Symbol Vertex → Symbol Vertex → Prop}
    (admissible : Candidate edges relation) {p q : Symbol Vertex} {leaf : Option Vertex}
    (h : relation p q) (hm : leaf ∈ Leaves p) : relation (.singleton leaf) q := by
  apply admissible.2.2.1 (.singleton leaf) q trivial
  intro a ha
  have eq : a = leaf := Finset.mem_singleton.mp ha
  exact ⟨p, h, eq.symm ▸ hm⟩

theorem common_anchor_full_closure {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop) (p q : Symbol Vertex) :
    Plus edges p q ↔ Canonical edges p q := by
  constructor
  · exact fun h => h _ (canonical_contains_input edges)
  · intro hc relation admissible
    cases p with
    | singleton a =>
      cases q with
      | singleton b =>
        change a = b at hc
        subst b
        exact admissible.1 _ trivial
      | anchored j =>
        cases a with
        | none =>
          exact candidate_singleton_under admissible (admissible.1 (.anchored j) hc)
            (by simp [Leaves])
        | some i =>
          obtain ⟨hi, _, hpath⟩ := hc
          exact candidate_singleton_under admissible
            (anchored_path_in_every_candidate edges relation admissible i j hi hpath)
            (by simp [Leaves])
    | anchored i =>
      cases q with
      | singleton b => exact False.elim hc
      | anchored j =>
        exact anchored_path_in_every_candidate edges relation admissible i j hc.1 hc.2.2

private theorem incident_of_reach_ne {Vertex : Type*} {edges : Vertex → Vertex → Prop}
    {v w : Vertex} (path : Reach edges v w) (different : v ≠ w) :
    Incident edges v ∧ Incident edges w := by
  induction path with
  | refl => exact False.elim (different rfl)
  | @tail u target prior edge ih =>
    refine ⟨?_, Or.inr ⟨u,edge⟩⟩
    by_cases equal : v = u
    · exact Or.inl ⟨target, equal.symm ▸ edge⟩
    · exact (ih equal).1

theorem reachability_preserves_pair_support {Vertex : Type*}
    (edges subsetEdges : Vertex → Vertex → Prop)
    (loopFree : ∀ v, ¬ edges v v) (sub : ∀ v w, subsetEdges v w → edges v w)
    (same : ∀ v w, Reach edges v w ↔ Reach subsetEdges v w)
    (v : Vertex) :
    Incident edges v ↔ Incident subsetEdges v := by
  constructor
  · rintro (⟨w, edge⟩ | ⟨w,edge⟩)
    · have ne : v ≠ w := fun eq => loopFree v (eq.symm ▸ edge)
      exact (incident_of_reach_ne ((same v w).mp (Relation.ReflTransGen.single edge)) ne).1
    · have ne : w ≠ v := fun eq => loopFree v (eq ▸ edge)
      exact (incident_of_reach_ne ((same w v).mp (Relation.ReflTransGen.single edge)) ne).2
  · rintro (⟨w, edge⟩ | ⟨w,edge⟩)
    · exact Or.inl ⟨w,sub _ _ edge⟩
    · exact Or.inr ⟨w,sub _ _ edge⟩

theorem closure_preservation_iff_reachability {Vertex : Type*} [DecidableEq Vertex]
    (edges subsetEdges : Vertex → Vertex → Prop)
    (loopFree : ∀ v, ¬ edges v v) (sub : ∀ v w, subsetEdges v w → edges v w) :
    (∀ p q, Plus edges p q ↔ Plus subsetEdges p q) ↔
      ∀ v w, Reach edges v w ↔ Reach subsetEdges v w := by
  simp_rw [common_anchor_full_closure]
  constructor
  · intro same v w
    constructor
    · intro path
      by_cases equal : v = w
      · exact equal ▸ Relation.ReflTransGen.refl
      · obtain ⟨hv,hw⟩ := incident_of_reach_ne path equal
        exact ((same (.anchored v) (.anchored w)).mp ⟨hv,hw,path⟩).2.2
    · exact fun path => Relation.ReflTransGen.mono sub v w path
  · intro same p q
    have support := reachability_preserves_pair_support edges subsetEdges loopFree sub same
    cases q with
    | singleton q => cases p <;> rfl
    | anchored j =>
      cases p with
      | singleton p =>
        cases p with
        | none => exact support j
        | some i => simp only [Canonical, support, same]
      | anchored i => simp only [Canonical, support, same]

theorem sccs_admit_binary_spine_ranks {Vertex : Type*} [Fintype Vertex]
    (edges : Vertex → Vertex → Prop) :
    ∃ depth : Vertex → ℕ,
      (∀ v w, Reach edges v w ∧ Reach edges w v → depth v = depth w) ∧
      ∀ v w, edges v w → ¬ Reach edges w v → depth v > depth w := by
  classical
  let future (v : Vertex) := Finset.univ.filter fun w => Reach edges v w
  have inclusion {v w : Vertex} (h : Reach edges v w) : future w ⊆ future v := by
    intro x hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hm).2⟩
  refine ⟨fun v => (future v).card, ?_, ?_⟩
  · intro v w h
    exact congrArg Finset.card (Finset.Subset.antisymm (inclusion h.2) (inclusion h.1))
  · intro v w edge noBack
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨inclusion (Relation.ReflTransGen.single edge), by
      intro eq
      have hv : v ∈ future v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      exact noBack (Finset.mem_filter.mp (eq.symm ▸ hv)).2⟩

theorem strong_component_path_cannot_leave {Vertex : Type*}
    (edges : Vertex → Vertex → Prop) (start visit finish : Vertex)
    (toward : Reach edges start visit) (after : Reach edges visit finish)
    (back : Reach edges finish start) :
    Reach edges start visit ∧ Reach edges visit start :=
  ⟨toward, after.trans back⟩

theorem quotient_cover_requires_arc {Component : Type*}
    (edges : Component → Component → Prop) (start finish : Component)
    (_ : ∀ a, ¬ Relation.TransGen edges a a)
    (reachable : Relation.TransGen edges start finish)
    (cover : ∀ mid, ¬ (Relation.TransGen edges start mid ∧
      Relation.TransGen edges mid finish)) :
    edges start finish := by
  cases reachable with
  | single edge => exact edge
  | tail prior last => exact False.elim (cover _ ⟨prior, Relation.TransGen.single last⟩)

private theorem first_step {Vertex : Type*} {edges : Vertex → Vertex → Prop} {a b : Vertex}
    (path : Reach edges a b) (hne : a ≠ b) : ∃ v, edges a v := by
  induction path with
  | refl => exact False.elim (hne rfl)
  | @tail u v prior last ih =>
    by_cases eq : a = u
    · exact ⟨v, eq.symm ▸ last⟩
    · exact ih eq

private theorem last_step {Vertex : Type*} {edges : Vertex → Vertex → Prop} {a b : Vertex}
    (path : Reach edges a b) (hne : a ≠ b) : ∃ v, edges v b := by
  cases path with
  | refl => exact False.elim (hne rfl)
  | tail _ edge => exact ⟨_, edge⟩

private def successorEmbedding {Vertex : Type*} (successor : Vertex → Vertex) :
    Vertex ↪ Vertex × Vertex where
  toFun v := (v, successor v)
  inj' _ _ h := congrArg Prod.fst h

private def successorEdges {Vertex : Type*} [Fintype Vertex] (successor : Vertex → Vertex) :
    Finset (Vertex × Vertex) :=
  Finset.univ.map (successorEmbedding successor)

private theorem successorEdges_card {Vertex : Type*} [Fintype Vertex]
    (successor : Vertex → Vertex) : (successorEdges successor).card = Fintype.card Vertex := by
  simp [successorEdges]

private theorem successorEdges_mem {Vertex : Type*} [Fintype Vertex]
    (successor : Vertex → Vertex) (v : Vertex) :
    (v, successor v) ∈ successorEdges successor :=
  Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

private theorem successorEdges_only {Vertex : Type*} [Fintype Vertex]
    {successor : Vertex → Vertex} {u v : Vertex} (h : (u, v) ∈ successorEdges successor) :
    successor u = v := by
  obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h
  change (w, successor w) = (u, v) at hw
  rcases Prod.mk.inj hw with ⟨rfl, eq⟩
  exact eq

theorem strong_budget_equivalent_to_cycle {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (arcs : Finset (Vertex × Vertex)) (large : 2 ≤ Fintype.card Vertex) :
    (∃ chosen : Finset (Vertex × Vertex),
        chosen ⊆ arcs ∧ chosen.card ≤ Fintype.card Vertex ∧ Strong chosen) ↔
      Hamiltonian arcs := by
  constructor
  · rintro ⟨chosen, sub, small, strong⟩
    let inst : Nontrivial Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have outgoing (u : Vertex) : ∃ v, (u, v) ∈ chosen := by
      obtain ⟨v, hv⟩ := exists_ne u
      exact first_step (strong u v) hv.symm
    choose successor hsucc using outgoing
    have succ_subset : successorEdges successor ⊆ chosen := by
      intro edge he
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp he
      exact hsucc v
    have all_chosen : successorEdges successor = chosen :=
      Finset.eq_of_subset_of_card_le succ_subset (by rwa [successorEdges_card])
    have surj : Function.Surjective successor := by
      intro v
      obtain ⟨u, hu⟩ := exists_ne v
      obtain ⟨w, hw⟩ := last_step (strong u v) hu
      rw [← all_chosen] at hw
      exact ⟨w, successorEdges_only hw⟩
    let cycle := Equiv.ofBijective successor ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
    refine ⟨cycle, fun u => sub (hsucc u), ?_⟩
    intro a b
    refine Relation.ReflTransGen.mono ?_ a b (strong a b)
    intro u v he
    change successor u = v
    exact successorEdges_only (all_chosen.symm ▸ he)
  · rintro ⟨cycle, present, strong⟩
    refine ⟨successorEdges cycle, ?_, (successorEdges_card cycle).le, ?_⟩
    · intro edge he
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp he
      exact present v
    · intro u v
      refine Relation.ReflTransGen.mono ?_ u v (strong u v)
      intro a b hab
      rw [← hab]
      exact successorEdges_mem cycle a

end MinimumClosureDraft.Proofs
