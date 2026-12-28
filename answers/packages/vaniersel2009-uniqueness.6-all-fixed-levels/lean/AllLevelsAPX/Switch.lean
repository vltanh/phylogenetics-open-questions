module

public import AllLevelsAPX.Growth

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {n k p v a c : ℕ} {S : Arcs}

theorem single_entry (E : Arcs) (sub : E ⊆ N.arcs.toFinset)
    (deg : N.toGraph.indeg c = 1) (edge : (a,c) ∈ E) :
    (E.filter (fun e => e.2 = c)).card = 1 := by
  have low : 0 < (E.filter (fun e => e.2 = c)).card :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨edge,rfl⟩⟩
  have high := (card_le_card (filter_subset_filter (fun e => e.2 = c) sub)).trans
    (parent_count N c)
  omega

namespace Bud

variable (w : Bud N n k p)

def refineEdges (S : Arcs) :=
  insert (w.u,w.b) (insert (w.b,p) (insert (w.b,w.t) (S.erase (w.u,p))))

theorem sub_refine (sw : Switching N S) : w.refineEdges S ⊆ w.grow.arcs.toFinset := by
  refine insert_subset (List.mem_toFinset.mpr w.ub) (insert_subset (List.mem_toFinset.mpr w.bp)
    (insert_subset (List.mem_toFinset.mpr w.bt) ?_))
  rintro ⟨a,c⟩ h
  obtain ⟨ne,edge⟩ := mem_erase.mp h
  exact List.mem_toFinset.mpr (w.keep (sw.edge edge) ne)

theorem sw_refine (sw : Switching N S) : Switching w.grow (w.refineEdges S) := by
  have sub := w.sub_refine sw
  refine ⟨sub,?_⟩
  intro v hv ne
  rcases mem_insert.mp hv with rfl|h
  · exact single_entry _ sub w.fresh_degrees.1 (mem_insert_self ..)
  rcases mem_insert.mp h with rfl|hv
  · exact single_entry _ sub w.fresh_degrees.2.2.1
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..)))
  by_cases eq : v = p
  · subst v
    exact single_entry _ sub ((w.old_degrees w.dest).1.trans w.single)
      (mem_insert_of_mem (mem_insert_self ..))
  · have same : (w.refineEdges S).filter (fun e => e.2 = v) = S.filter (fun e => e.2 = v) := by
      ext ⟨a,c⟩
      simp only [refineEdges,mem_filter,mem_erase,mem_insert,Prod.mk.injEq]
      have := w.nb hv
      have := w.nt hv
      grind
    rw [same]
    exact sw.2 _ hv ne

def collapse (v : ℕ) := if v = w.b ∨ v = w.t then p else v

def site (v : ℕ) := if v = p then w.b else v

theorem collapse_old (hv : v ∈ N.V) : w.collapse v = v := by
  simp [collapse,(w.nb hv).symm,(w.nt hv).symm]

theorem collapse_site (hv : v ∈ N.V) : w.collapse (w.site v) = v := by
  by_cases eq : v = p
  · simp [site,collapse,eq]
  · simp only [site,ite_eq_right eq,w.collapse_old hv]

theorem bp_mem : (w.b,p) ∈ w.refineEdges S := mem_insert_of_mem (mem_insert_self ..)
theorem bt_mem : (w.b,w.t) ∈ w.refineEdges S :=
  mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))

theorem site_old (v : ℕ) : reaches (w.refineEdges S) (w.site v) v := by
  by_cases eq : v = p
  · subst v; rw [site,ite_eq_left rfl]
    exact .single w.bp_mem
  · rw [site,ite_eq_right eq]; exact .refl

theorem from_old (sw : Switching N S) (h : reaches S a c) :
    reaches (w.refineEdges S) (w.site a) (w.site c) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ e ih =>
    have pre := ih.trans (w.site_old x)
    by_cases eq : y = p
    · subst y
      rw [show w.site p = w.b by simp [site]]
      rw [only_source w.single (sw.edge e) w.edge] at pre
      exact pre.tail (mem_insert_self ..)
    · rw [show w.site y = y by simp [site,eq]]
      exact pre.tail (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨fun h => eq (Prod.mk.inj h).2,e⟩))))

theorem to_old (sw : Switching N S) (h : reaches (w.refineEdges S) a c) :
    reaches S (w.collapse a) (w.collapse c) := by
  have e : (w.u,p) ∈ S := by
    have ne : p ≠ N.root := fun eq => by
      have deg := w.single; rw [eq,w.rt.2.1] at deg; contradiction
    obtain ⟨x,hx⟩ := sw.parent w.dest ne
    rwa [only_source w.single (sw.edge hx) w.edge] at hx
  induction h with
  | refl => exact .refl
  | @tail x y _ edge ih =>
    simp only [refineEdges,mem_insert,Prod.mk.injEq,mem_erase] at edge
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,ex⟩
    · rw [w.collapse_old w.source] at ih
      simp only [collapse, true_or, ↓reduceIte]
      exact ih.tail e
    · rw [w.collapse_old w.dest]
      simpa [collapse] using ih
    · simpa [collapse] using ih
    · obtain ⟨hx,hy⟩ := w.rt.2.2.2.1 _ (sw.edge ex)
      rw [w.collapse_old hx] at ih
      rw [w.collapse_old hy]
      exact ih.tail ex

theorem reaches_old (sw : Switching N S) (ha : a ∈ N.V) (hc : c ∈ N.V) :
    reaches (w.refineEdges S) (w.site a) c ↔ reaches S a c := by
  constructor
  · intro h
    simpa only [w.collapse_old hc,w.collapse_site ha] using w.to_old sw h
  · exact fun h => (w.from_old sw h).trans (w.site_old c)

theorem reaches_new (sw : Switching N S) (ha : a ∈ N.V) :
    reaches (w.refineEdges S) (w.site a) w.t ↔ reaches S a p := by
  constructor
  · intro h
    have h' := w.to_old sw h
    rw [w.collapse_site ha] at h'
    simpa [collapse] using h'
  · intro h
    have x := w.from_old sw h
    change reaches _ _ (if p = p then w.b else p) at x
    rw [ite_eq_left rfl] at x
    exact x.tail w.bt_mem

theorem site_live (ha : a ∈ N.V) : w.site a ∈ w.grow.V := by
  unfold site
  split
  · exact mem_insert_self ..
  · exact w.old ha

end Bud

end AllLevelsAPX
