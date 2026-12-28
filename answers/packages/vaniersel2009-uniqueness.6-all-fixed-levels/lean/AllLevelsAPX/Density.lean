module

public import AllLevelsAPX.Terminals

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {n k a b c p u v w : ℕ} {S : Arcs}

theorem switching_exists (rt : rooted N.toGraph) : ∃ S, Switching N S := by
  have parent (v : ℕ) : ∃ u, v ∈ N.V → v ≠ N.root → N.toGraph.rel u v := by
    by_cases hv : v ∈ N.V ∧ v ≠ N.root
    · obtain ⟨u, _, e⟩ := (rt.2.2.2.2.1 v hv.1).cases_tail.resolve_left hv.2
      exact ⟨u, fun _ _ => e⟩
    · exact ⟨0, fun h g => False.elim (hv ⟨h,g⟩)⟩
  choose P hp using parent
  let S := (N.V.erase N.root).image fun v => (P v, v)
  refine ⟨S, ?_, ?_⟩
  · intro e he
    obtain ⟨v, h, rfl⟩ := mem_image.mp he
    obtain ⟨ne, hv⟩ := mem_erase.mp h
    exact List.mem_toFinset.mpr (hp v hv ne)
  · intro v hv ne
    have eq : S.filter (fun e => e.2 = v) = {(P v,v)} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_filter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨ne,hv⟩), rfl⟩, ?_⟩
      intro a ha
      obtain ⟨t, eq⟩ := mem_filter.mp ha
      obtain ⟨u, _, rfl⟩ := mem_image.mp t
      change u = v at eq
      rw [eq]
    rw [eq, card_singleton]

theorem label_tip (valid : Valid N n k) (ha : a < n) :
    N.leaf a ∈ N.V ∧ N.toGraph.outdeg (N.leaf a) = 0 := by
  have hx : N.leaf a ∈ (range n).image N.leaf := mem_image_of_mem _ (mem_range.mpr ha)
  rw [valid.2.2.2.2.2.1] at hx
  exact mem_filter.mp hx

theorem child_count (N : Network) (p : ℕ) :
    (N.arcs.toFinset.filter (fun e => e.1 = p)).card ≤ N.toGraph.outdeg p := by
  simpa [List.toFinset_filter, Graph.outdeg] using
    List.toFinset_card_le (N.arcs.filter (fun e => e.1 == p))

theorem tip_stop (valid : Valid N n k) (ha : a < n)
    (path : N.toGraph.anc (N.leaf a) u) : N.leaf a = u := by
  rcases path.cases_head with eq|⟨v, h, _⟩
  · exact eq
  · have low : 0 < (N.arcs.toFinset.filter (fun e => e.1 = N.leaf a)).card :=
      card_pos.mpr ⟨(_,v), mem_filter.mpr ⟨List.mem_toFinset.mpr h, rfl⟩⟩
    exact False.elim (by have := (child_count N (N.leaf a)).trans (label_tip valid ha).2.le; omega)

theorem distinct_tips (valid : Valid N n k) (ha : a < n) (hb : b < n) (ne : a ≠ b)
    (_pa : reaches S p (N.leaf a)) (pb : reaches S p (N.leaf b)) (sw : Switching N S) :
    p ≠ N.leaf a := by
  intro eq
  rw [eq] at pb
  have := tip_stop valid ha (sw.path pb)
  exact ne (valid.2.2.2.2.1 (mem_range.mpr ha) (mem_range.mpr hb) this)

theorem child_pair (valid : Valid N n k) (hp : p ∈ N.V)
    (au : N.toGraph.rel p u) (av : N.toGraph.rel p v) (aw : N.toGraph.rel p w) :
    u = v ∨ u = w ∨ v = w := by
  have upper : N.toGraph.outdeg p ≤ 2 := by
    by_cases eq : p = N.root
    · rw [eq, valid.1.2.2.1]
    rcases valid.2.2.2.2.2.2 p hp eq with h|h
    · rcases h.2 with e|e <;> omega
    · exact h.2.le.trans (by decide : 1 ≤ 2)
  have sub : ({(p,u), (p,v), (p,w)} : Arcs) ⊆ N.arcs.toFinset.filter (fun e => e.1 = p) :=
    insert_subset (mem_filter.mpr ⟨List.mem_toFinset.mpr au, rfl⟩)
      (insert_subset (mem_filter.mpr ⟨List.mem_toFinset.mpr av, rfl⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨List.mem_toFinset.mpr aw, rfl⟩)))
  by_contra! ne
  have low := (card_le_card sub).trans ((child_count N p).trans upper)
  simp [ne.1, ne.2.1, ne.2.2] at low

theorem dense_display (valid : Valid N n k) (ha : a < n) (hb : b < n) (hc : c < n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    displayed N (query a b c) ∨ displayed N (query a c b) ∨ displayed N (query b c a) := by
  obtain ⟨S, sw⟩ := switching_exists (N := N) valid.1
  let C := N.V.filter fun w => reaches S w (N.leaf a) ∧
    reaches S w (N.leaf b) ∧ reaches S w (N.leaf c)
  have root : N.root ∈ C := mem_filter.mpr ⟨valid.1.1, sw.total valid.1 (label_tip valid ha).1,
    sw.total valid.1 (label_tip valid hb).1, sw.total valid.1 (label_tip valid hc).1⟩
  obtain ⟨p, hp, best⟩ := C.exists_max_image (height N.toGraph) ⟨_, root⟩
  obtain ⟨pv, pa, pb, pc⟩ := mem_filter.mp hp
  have not (u : ℕ) (e : (p,u) ∈ S) : ¬(reaches S u (N.leaf a) ∧
      reaches S u (N.leaf b) ∧ reaches S u (N.leaf c)) := by
    intro hh
    have live := (valid.1.2.2.2.1 _ (sw.edge e)).2
    exact (height_step valid.1 (sw.edge e)).not_ge (best u (mem_filter.mpr ⟨live, hh⟩))
  obtain ⟨u, pu, ua⟩ := pa.cases_head.resolve_left (distinct_tips valid ha hb ab pa pb sw)
  obtain ⟨v, pv', vb⟩ := pb.cases_head.resolve_left (distinct_tips valid hb hc bc pb pc sw)
  obtain ⟨w, pw, wc⟩ := pc.cases_head.resolve_left (distinct_tips valid hc ha (Ne.symm ac) pc pa sw)
  have live (u : ℕ) (e : (p,u) ∈ S) : u ∈ N.V := (valid.1.2.2.2.1 _ (sw.edge e)).2
  rw [display_query, display_query, display_query]
  rcases child_pair valid pv (sw.edge pu) (sw.edge pv') (sw.edge pw) with rfl|rfl|rfl
  · exact Or.inl ⟨S, sw, _, live _ pu, ua, vb, fun h => not _ pu ⟨ua,vb,h⟩⟩
  · exact Or.inr (Or.inl ⟨S, sw, _, live _ pu, ua, wc, fun h => not _ pu ⟨ua,h,wc⟩⟩)
  · exact Or.inr (Or.inr ⟨S, sw, _, live _ pv', vb, wc, fun h => not _ pv' ⟨h,vb,wc⟩⟩)

theorem active_frame (k : ℕ) (hk : 1 ≤ k) (valid : Valid (frame k) (markerSides k).length k) :
    Active k := by
  intro a ha
  let n := (markerSides k).length
  have size : 3 ≤ n := by
    dsimp [n]; rw [frame_marker_count k hk]; split <;> omega
  let b := if a = 0 then 1 else 0
  let c := if a = 2 then 1 else 2
  have facts : b < n ∧ c < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    by_cases h0 : a = 0
    · subst a; norm_num [b, c]; omega
    by_cases h2 : a = 2
    · subst a; norm_num [b, c]; omega
    simp [b, c, h0, h2]; omega
  obtain ⟨hb,hc,ab,ac,bc⟩ := facts
  have inProfile (i j l : ℕ) (hi : i < n) (hj : j < n) (hl : l < n)
      (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) : query i j l ∈ profile n := by
    simp only [profile, query, mem_filter, mem_product, mem_range]
    omega
  rcases dense_display valid ha hb hc ab ac bc with p|p|p
  · exact ⟨_, mem_filter.mpr ⟨inProfile a b c ha hb hc ab ac bc, p⟩, by simp⟩
  · exact ⟨_, mem_filter.mpr ⟨inProfile a c b ha hc hb ac ab (Ne.symm bc), p⟩, by simp⟩
  · exact ⟨_, mem_filter.mpr ⟨inProfile b c a hb hc ha bc (Ne.symm ab) (Ne.symm ac), p⟩, by simp⟩

end AllLevelsAPX
