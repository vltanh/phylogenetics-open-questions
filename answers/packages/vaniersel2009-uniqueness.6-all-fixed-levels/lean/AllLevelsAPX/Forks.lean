module

public import AllLevelsAPX.Order
public import AllLevelsAPX.Labels

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {x a b c s u v w p q h t : ℕ} {S : Arcs}

theorem parent_count (N : Network) (v : ℕ) :
    (N.arcs.toFinset.filter (fun e => e.2 = v)).card ≤ N.toGraph.indeg v := by
  simpa [List.toFinset_filter, Graph.indeg] using
    List.toFinset_card_le (N.arcs.filter (fun e => e.2 == v))

theorem incoming_edge (h : N.toGraph.rel u v) :
    (u,v) ∈ N.arcs.toFinset.filter (fun e => e.2 = v) :=
  mem_filter.mpr ⟨List.mem_toFinset.mpr h, rfl⟩

theorem only_source (h : N.toGraph.indeg v = 1) (f : N.toGraph.rel u v)
    (g : N.toGraph.rel w v) : u = w :=
  congrArg Prod.fst (card_le_one.mp ((parent_count N v).trans h.le)
    _ (incoming_edge f) _ (incoming_edge g))

theorem other_source (h : N.toGraph.indeg v = 2)
    (f : N.toGraph.rel u v) (g : N.toGraph.rel w v) (j : N.toGraph.rel q v)
    (hu : u ≠ q) (hw : w ≠ q) : u = w := by
  by_contra ne
  have sub : ({(u,v), (w,v), (q,v)} : Arcs) ⊆
      N.arcs.toFinset.filter (fun e => e.2 = v) := by
    refine insert_subset (incoming_edge f) (insert_subset (incoming_edge g) ?_)
    exact singleton_subset_iff.mpr (incoming_edge j)
  have upper := (card_le_card sub).trans ((parent_count N v).trans h.le)
  simp [ne, hu, hw] at upper

theorem step_retained (rt : rooted N.toGraph) (sw : Switching N S)
    (e : stepTo N x u v) : (u,v) ∈ S := by
  have vv : v ∈ N.V := (rt.2.2.2.1 _ e.1.1).2
  have ne : v ≠ N.root := by
    intro eq
    have := e.2
    rw [eq, rt.2.1] at this
    contradiction
  obtain ⟨w, edge⟩ := sw.parent vv ne
  have := only_source e.2 (sw.edge edge) e.1.1
  rwa [this] at edge

theorem Arm.on_switch (path : Arm N x u v) (rt : rooted N.toGraph)
    (sw : Switching N S) : reaches S u v :=
  Relation.ReflTransGen.mono (fun _ _ e => step_retained rt sw e) _ _ path

theorem Arm.path (path : Arm N x u v) : N.toGraph.anc u v :=
  Relation.ReflTransGen.mono (r := stepTo N x) (fun _ _ e => e.1.1) _ _ path

theorem arm_forward (first : Arm N x p u) (second : Arm N x p v) :
    Arm N x u v ∨ Arm N x v u := by
  apply Relation.ReflTransGen.total_of_right_unique _ first second
  intro a b c h g
  exact g.1.2.2 _ h.1.1 h.1.2.1

theorem arm_backward (first : Arm N x u p) (second : Arm N x v p) :
    Arm N x u v ∨ Arm N x v u := by
  have back : Relator.RightUnique (Function.swap (stepTo N x)) := by
    intro a b c h g
    exact only_source h.2 h.1.1 g.1.1
  have hp : Relation.ReflTransGen (Function.swap (stepTo N x)) p u :=
    Relation.ReflTransGen.swap _ _ first
  have hq : Relation.ReflTransGen (Function.swap (stepTo N x)) p v :=
    Relation.ReflTransGen.swap _ _ second
  rcases Relation.ReflTransGen.total_of_right_unique back hp hq with q|q
  · exact Or.inr (Relation.ReflTransGen.swap _ _ q)
  · exact Or.inl (Relation.ReflTransGen.swap _ _ q)

theorem arm_end (path : Arm N x u v) (terminal : follows N x u t)
    (deg : N.toGraph.indeg t = 2) : u = v := by
  rcases path.cases_head with eq|⟨b, e, _⟩
  · exact eq
  · have h := e.2
    rw [terminal.2.2 b e.1.1 e.1.2.1, deg] at h
    contradiction

theorem Fork.to_X (F : Fork N x h a) : N.toGraph.anc F.r (N.leaf x) :=
  (F.second.path.tail F.other.1).trans F.other.2.1

theorem mate_fixed (rt : rooted N.toGraph) (F : Fork N x h a) (G : Fork N x h b) :
    F.r = G.r :=
  anc_unique rt (G.mate.greatest (F.mate.to_taxon rt) F.to_X)
    (F.mate.greatest (G.mate.to_taxon rt) G.to_X)

theorem same_predecessor (rt : rooted N.toGraph) (F : Fork N x h a) (G : Fork N x h b) :
    F.u = G.u := by
  have bg := G.second
  rw [← mate_fixed rt F G] at bg
  have mates : F.v = G.v := by
    rcases arm_forward F.second bg with p|p
    · exact arm_end p F.other F.reticulation
    · exact (arm_end p G.other G.reticulation).symm
  have lower := G.other
  rw [← mates] at lower
  have sink := F.other.2.2 _ lower.1 lower.2.1
  have last := G.attach.1
  rw [sink] at last
  exact other_source F.reticulation F.attach.1 last F.other.1 F.distinct
    (by rw [mates]; exact G.distinct)

theorem display_query (N : Network) (x b a : ℕ) :
    displayed N (query x b a) ↔
    ∃ S, Switching N S ∧ ∃ w ∈ N.V, reaches S w (N.leaf x) ∧
      reaches S w (N.leaf b) ∧ ¬reaches S w (N.leaf a) := by
  rcases le_total x b with le|le
  · simp only [query, min_eq_left le, max_eq_right le, displayed, Switching, reaches, and_assoc]
  · simp only [query, min_eq_right le, max_eq_left le, displayed, Switching, reaches, and_assoc]
    simp only [and_left_comm]

theorem comparison_arm (rt : rooted N.toGraph) (F : Fork N x h a) (G : Fork N x h b)
    (score : displayed N (query x b a)) : Arm N x F.p G.p ∧ F.p ≠ G.p := by
  have no : ¬Arm N x G.p F.p := by
    intro p
    obtain ⟨S, sw, _, _, wx, wb, na⟩ := (display_query N x b a).mp score
    exact na (((G.exit.up_switch sw wb wx).trans (p.on_switch rt sw)).trans
      (F.exit.on_switch rt sw))
  have bg := G.first
  rw [← same_predecessor rt F G] at bg
  exact ⟨(arm_backward F.first bg).resolve_right no,
    fun eq => no (by rw [eq]; exact .refl)⟩


theorem comparable_terminal (rt : rooted N.toGraph)
    (path : Arm N x p u) (endU : follows N x u s) (endV : follows N x v s)
    (deg : N.toGraph.indeg s = 2) (pv : N.toGraph.anc p v) : u = v := by
  have vx := (show N.toGraph.anc v s from .single endV.1).trans endV.2.1
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases pv.cases_head with eq|⟨b, edge, tail⟩
    · exact eq
    have := endU.2.2 _ edge (tail.trans vx)
    subst b
    exact False.elim ((height_mono tail).not_gt (height_step rt endV.1))
  | @head a b step _ ih =>
    rcases pv.cases_head with eq|⟨z, edge, tail⟩
    · subst a
      have hb : b = s := endV.2.2 _ step.1.1 step.1.2.1
      have := step.2
      rw [hb, deg] at this
      contradiction
    · have h := step.1.2.2 _ edge (tail.trans vx)
      subst z
      exact ih tail

theorem Fork.apart (F : Fork N x h a) (rt : rooted N.toGraph) :
    ¬N.toGraph.anc F.p F.r ∧ ¬N.toGraph.anc F.r F.p := by
  constructor
  · exact fun h => F.distinct (comparable_terminal rt F.first F.attach F.other
      F.reticulation (h.trans F.second.path))
  · exact fun h => F.distinct (comparable_terminal rt F.second F.other F.attach
      F.reticulation (h.trans F.first.path)).symm

theorem comparison_order (rt : rooted N.toGraph) (F : Fork N x h a) (G : Fork N x h b)
    (score : displayed N (query x b a)) : Precedes N a b := by
  obtain ⟨path, ne⟩ := comparison_arm rt F G score
  apply side_precedence rt F.exit (path.path.trans (G.exit.to_taxon rt))
  obtain ⟨q, pq, qg⟩ := path.cases_head.resolve_left ne
  have qto := Arm.path qg
  refine ⟨q, G.r, G.sink, pq.1.1, qto.trans (G.exit.to_taxon rt),
    (qto.trans G.first.path).tail G.attach.1, G.second.path.tail G.other.1, ?_⟩
  have apart := F.apart rt
  rwa [mate_fixed rt F G] at apart

end AllLevelsAPX
