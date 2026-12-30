module

public import FixedTreeParsimony.Strands

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- Assign independent values on named internal vertices and observed tips. -/
theorem decorate {α : Type} (f : ℕ → ℕ → α) (g : ℕ → α) :
    ∃ τ : Vertex → α, (∀ k x, τ (mark k x) = f k x) ∧ ∀ x, τ (.inr x) = g x := by
  have h (v : Vertex) :
      ∃ a, (∀ k x, v = mark k x → a = f k x) ∧ ∀ x, v = .inr x → a = g x := by
    by_cases he : ∃ k x, v = mark k x
    · obtain ⟨k,x,rfl⟩ := he
      exact ⟨f k x,by simp,by simp⟩
    cases v with
    | inl u => exact ⟨g 0,fun k x h => (he ⟨_,_,h⟩).elim,by simp⟩
    | inr y => exact ⟨g y,by simp,by simp⟩
  choose τ ht using h
  exact ⟨τ,fun _ _ => (ht _).1 _ _ rfl,fun _ => (ht _).2 _ rfl⟩

namespace Graft

variable {n : ℕ} {d : Draw} {s : Trail}

/-- Address depth on the selected tree collapses exactly the incoming steps
of unary recipients in the target drawing. -/
theorem layer (p : Plan (range n) 0 d s) :
    ∃ r : Vertex → ℕ, ∀ e ∈ d.arcs,
      if e.2 ∈ d.mids then r e.1 = r e.2 else r e.1 < r e.2 := by
  obtain ⟨w,_,hw⟩ := d.wired p.nd p.clean
  obtain ⟨orig,ho,hm⟩ := w.clone
  refine ⟨fun z => (orig z).length,?_⟩
  intro e he
  obtain ⟨f,hf,h⟩ := (w.arcs _).mp he
  have h1 : orig e.1 = f.1 := by
    rcases List.mem_cons.mp (line_source h) with hx|hx
    · rw [hx,ho _ (edge_spec hf).1]
    · exact hm _ hf _ hx
  rcases List.mem_append.mp (line_nodes h).2 with hx|hx
  · have hmid : e.2 ∈ d.mids := Draw.locate.mpr ⟨_,hf,hw ▸ hx⟩
    simp [hmid,h1,hm _ hf _ hx]
  · have hz := List.mem_singleton.mp hx
    have hnm : e.2 ∉ d.mids := by
      intro h
      obtain ⟨g,hg,h⟩ := Draw.locate.mp h
      exact (w.mid _ hg _ (hw.symm ▸ h)).2.2 _ (edge_spec hf).2.1 hz.symm
    rw [ite_eq_right hnm]
    dsimp only
    rw [h1,hz,ho _ (edge_spec hf).2.1]
    obtain ⟨b,hb⟩ := (edge_spec hf).2.2
    simp [hb]

structure Schedule (d : Draw) (n : ℕ) (r : Vertex → ℕ) (j : ℕ) (τ : Vertex → ℕ) : Prop where
  levels : ∀ x, τ (rail x) = x
  saved : ∀ x, τ (pocket x) = n + 1 + r (recv x) + j
  branch : ∀ x ∈ sideTaxa n, τ (.inr (paddedTaxon n x)) = n + 3 + r (recv x)
  inner : ∀ v ∈ d.nodes, τ v = n + 2 + r v

theorem schedule (p : Plan (range n) 0 d s) (r : Vertex → ℕ) (j : ℕ) :
    ∃ τ, Schedule d n r j τ := by
  obtain ⟨τ,h1,h2⟩ := decorate
    (fun k x => if k = 2 then x else if k = 3 then n + 1 + r (recv x) + j
      else n + 2 + r (mark k x))
    (fun x => if x < n then n + 2 + r (.inr x) else n + 3 + r (recv (x + 1 - n)))
  refine ⟨τ,fun _ => by simp [rail,h1],fun _ => by simp [pocket,h1],?_,?_⟩
  · intro x hx
    have h := (side_mem.mp hx).1
    rw [h2,ite_eq_right (by unfold paddedTaxon; omega)]
    rw [show paddedTaxon n x + 1 - n = x by unfold paddedTaxon; omega]
  · intro v hv
    obtain ⟨x,hx,h⟩ := (p.nodes _).mp hv
    rcases h with rfl|⟨_,rfl|rfl⟩ <;> simp [h1,h2,mem_range.mp hx,donor,recv]

theorem route_times (p : Plan (range n) 0 d s) {r : Vertex → ℕ}
    (hr : ∀ e ∈ d.arcs, if e.2 ∈ d.mids then r e.1 = r e.2 else r e.1 < r e.2)
    {τ : Vertex → ℕ} {j : ℕ} (t : Schedule d n r j τ)
    (hj : j ≤ 1) {e : Arc} (h : shared n s e) : τ e.1 < τ e.2 := by
  have hn := mem_range.mp p.lead
  rcases h with h|h
  · rcases rails_kind (fun _ => side_mem.mp) (side_order _) h with
      ⟨x,y,hx,_,rfl⟩|⟨x,hx,rfl|rfl⟩
    · simpa [t.levels]
    · have h := (side_mem.mp hx).2
      dsimp only
      rw [t.levels,t.saved]
      omega
    · dsimp only
      rw [t.saved,t.branch _ hx]
      omega
  · have he := (paths_selected p).mpr (Or.inl h)
    obtain ⟨w,_,_⟩ := d.wired p.nd p.clean
    rcases mem_insert.mp he with he|he
    · have htop := (w.node [] (addresses_root _)).1
      rw [w.base,List.mem_toFinset] at htop
      rw [he]
      dsimp only
      rw [t.levels,t.inner _ htop]
      have h0 := last_small hn (fun _ h => (side_mem.mp h).2)
      omega
    · obtain ⟨h1,h2,_⟩ := w.points he
      have hh : e.2 ∉ d.mids := by
        intro hx
        obtain ⟨i,_,_,h2⟩ := (p.mids _).mp hx
        exact shared_ok p (Or.inr h) _ h2
      have h3 := hr _ he
      rw [ite_eq_right hh] at h3
      rw [t.inner _ (List.mem_toFinset.mp h1),t.inner _ (List.mem_toFinset.mp h2)]
      omega

theorem event_times (p : Plan (range n) 0 d s) {r : Vertex → ℕ}
    (hr : ∀ e ∈ d.arcs, if e.2 ∈ d.mids then r e.1 = r e.2 else r e.1 < r e.2)
    {τ : Vertex → ℕ} {j : ℕ} (t : Schedule d n r j τ)
    {i} (hi : i ∈ sideTaxa n) : τ (donor i) = τ (recv i) := by
  have he : event i ∈ d.arcs := by
    have h := (paths_selected (e := event i) (z := rail 0) p).mpr (Or.inr ⟨_,hi,rfl⟩)
    exact (mem_insert.mp h).resolve_left (by simp [event,rail,donor])
  obtain ⟨h0,h1⟩ := side_mem.mp hi
  have hm : (event i).2 ∈ d.mids := (p.mids _).mpr ⟨_,mem_range.mpr h1,h0.ne',rfl⟩
  have h := hr _ he
  rw [ite_eq_left hm] at h
  obtain ⟨w,_,_⟩ := d.wired p.nd p.clean
  obtain ⟨ha,hb,_⟩ := w.points he
  change τ (event i).1 = τ (event i).2
  rw [t.inner _ (List.mem_toFinset.mp ha),t.inner _ (List.mem_toFinset.mp hb)]
  exact congrArg (n+2+·) h

theorem legal (p : Plan (range n) 0 d s) (hn : 2 ≤ n) :
    (instanceNet n s).valid (paddedCaterpillar n) (n-1) := by
  obtain ⟨r,hr⟩ := layer p
  obtain ⟨τ,hτ⟩ := schedule p r 0
  obtain ⟨γ,hγ⟩ := schedule p r 1
  rw [←upright_erase (s := s)]
  apply network_valid (upright_free p) (upright_clean p) (thickness n).le
    (endpoints p hn) τ γ
  · intro e he
    rcases (species_arc hn).mp (mem_insert_of_mem he) with h|⟨i,hi,rfl⟩
    · refine ⟨route_times p hr hτ (by decide) h,?_⟩
      rw [ite_eq_right (by
        rintro ⟨i,_,h'⟩
        exact shared_ok p h _ h')]
      exact route_times p hr hγ (by decide) h
    · have h0 := side_mem.mp hi
      have hrc : recv i ∈ d.nodes := (p.nodes _).mpr
        ⟨_,mem_range.mpr h0.2,Or.inr ⟨h0.1.ne',Or.inr rfl⟩⟩
      rw [ite_eq_left ⟨_,List.mem_toFinset.mpr hi,rfl⟩]
      dsimp only
      rw [hτ.saved,hγ.saved,hτ.inner _ hrc,hγ.inner _ hrc]
      omega
  · intro i hi
    exact ⟨event_times p hr hτ (List.mem_toFinset.mp hi),
      event_times p hr hγ (List.mem_toFinset.mp hi)⟩

theorem displays (p : Plan (range n) 0 d s) (hn : 2 ≤ n) :
    Subdivision (addDummyBackbone n d.erase) (instanceNet n s).vertices
      (instanceNet n s).takeTransfers (instanceNet n s).root (instanceNet n s).labels := by
  rw [select_eq p hn]
  change Subdivision _ (species n s).nodes.toFinset _ (species n s).top tags
  rw [same_top (d := d) hn,species,same_vertices p hn,←chosen_erase]
  obtain ⟨w,_,_⟩ := Draw.wired (switched n d) (chosen_free p) (chosen_clean p)
  exact w.subdivision

end Graft

end
end FixedTreeParsimony
