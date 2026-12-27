module

public import SignedParsimony.Topology

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {u v w r h k : ℕ}

abbrev starts (N : Network) := insert N.root N.reticulations

abbrev TreePath (N : Network) := ReflTransGen (treeArc N)

lemma path_lift (p : TreePath N u v) : ReflTransGen (arcRel N.arcs) u v :=
  ReflTransGen.mono (fun _ _ e => e.1) _ _ p

lemma start_node (hr : r ∈ starts N) : r ∈ N.nodes := by
  rcases mem_insert.mp hr with h|h
  · exact h.symm ▸ root_in N
  exact (mem_filter.mp h).1

lemma path_node (hr : r ∈ starts N) (p : TreePath N r v) : v ∈ N.nodes := by
  rcases p.cases_tail with he|⟨u,_,e⟩
  · exact he.symm ▸ start_node hr
  exact target_in e.1

lemma after_start (b : N.Binary) (e : treeArc N u v) : v ∉ starts N :=
  fun h => (mem_insert.mp h).elim (target_ne b e.1) e.2

lemma path_start (b : N.Binary) (hr : r ∈ starts N) (p : TreePath N u r) : r = u := by
  rcases p.cases_tail with e|⟨v,_,e⟩
  · exact e
  exact (after_start b e hr).elim

lemma exists_start (b : N.Binary) (hv : v ∈ N.nodes) :
    ∃ r ∈ starts N, TreePath N r v := by
  refine forward b (fun x => ∃ r ∈ starts N, TreePath N r x) ?_ _ hv
  intro x hx ih
  by_cases h : x ∈ starts N
  · exact ⟨x,h,.refl⟩
  obtain ⟨u,hu⟩ := has_parent b hx (fun e => h (mem_insert.mpr (.inl e)))
  have e := parent_iff.mp hu
  obtain ⟨r,hr,p⟩ := ih _ e
  exact ⟨r,hr,.tail p ⟨e,fun hh => h (mem_insert.mpr (.inr hh))⟩⟩

lemma unique_start (b : N.Binary) (hr : r ∈ starts N) (hk : k ∈ starts N)
    (p : TreePath N r v) (q : TreePath N k v) : r = k := by
  induction p with
  | refl => exact path_start b hr q
  | @tail x y _ e ih =>
    obtain ⟨w,qw,ew⟩ := q.cases_tail.resolve_left
      (fun t => after_start b e (t.symm ▸ hk))
    exact ih (unique_previous b e ew.1 ▸ qw)

noncomputable def home (N : Network) (v : ℕ) : ℕ :=
  if h : ∃ r ∈ starts N, TreePath N r v then h.choose else N.root

lemma home_spec (b : N.Binary) (hv : v ∈ N.nodes) :
    home N v ∈ starts N ∧ TreePath N (home N v) v := by
  have h := exists_start b hv
  rw [home,dite_eq_left h]
  exact h.choose_spec

lemma home_eq (b : N.Binary) (hr : r ∈ starts N) (p : TreePath N r v) :
    home N v = r := by
  obtain ⟨h,q⟩ := home_spec b (path_node hr p)
  exact unique_start b h hr q p

lemma home_same (b : N.Binary) (e : treeArc N u v) : home N v = home N u :=
  have h := home_spec b (source_in e.1)
  home_eq b h.1 (.tail h.2 e)

@[simp] lemma root_base (N : Network) : N.root ∈ rootComponent N :=
  mem_filter.mpr ⟨root_in _,.refl⟩

lemma base_node (h : u ∈ rootComponent N) : u ∈ N.nodes := (mem_filter.mp h).1

lemma base_path (h : u ∈ rootComponent N) : TreePath N N.root u := (mem_filter.mp h).2

lemma base_not_retic (b : N.Binary) (hu : u ∈ rootComponent N) : u ∉ N.reticulations := by
  intro h
  exact retic_ne b h (path_start b (mem_insert.mpr (.inr h)) (base_path hu))

lemma base_parent (b : N.Binary) (hv : v ∈ rootComponent N) (e : (u,v) ∈ N.arcs) :
    u ∈ rootComponent N := by
  obtain ⟨w,p,f⟩ := (base_path hv).cases_tail.resolve_left (target_ne b e)
  exact mem_filter.mpr ⟨source_in e,unique_previous b f e ▸ p⟩

lemma base_child (hu : u ∈ rootComponent N) (e : treeArc N u v) :
    v ∈ rootComponent N := mem_filter.mpr ⟨target_in e.1,.tail (base_path hu) e⟩

lemma retic_parent (s : SemiSimplex N) (hh : h ∈ N.reticulations)
    (hu : u ∈ N.parents h) : u ∈ free N := by
  have e := parent_iff.mp hu
  have hv := source_in e
  obtain ⟨r,hr,p⟩ := exists_start s.1.1 hv
  rcases mem_insert.mp hr with t|hr
  · subst r
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,p⟩,source_internal e⟩
  exact (s.2 _ hr _ hh (.tail' (path_lift p) e)).elim

lemma pendant_head (hh : h ∈ N.reticulations) : h ∈ pendant N h :=
  mem_filter.mpr ⟨(mem_filter.mp hh).1,.refl⟩

lemma pendant_not_root (b : N.Binary) (hh : h ∈ N.reticulations)
    (hv : v ∈ pendant N h) : v ≠ N.root := by
  rintro rfl
  exact retic_ne b hh (path_start b (mem_insert_self ..) (mem_filter.mp hv).2).symm

lemma pendant_parent (b : N.Binary) (hv : v ∈ (pendant N h).erase h) :
    ∃ u ∈ pendant N h, N.parents v = {u} := by
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  obtain ⟨u,p,e⟩ := ((mem_filter.mp hv).2.cases_tail.resolve_left ne)
  exact ⟨u,mem_filter.mpr ⟨source_in e.1,p⟩,tree_parent b e⟩

lemma home_base (b : N.Binary) (hv : v ∈ rootComponent N) : home N v = N.root :=
  home_eq b (mem_insert_self ..) (base_path hv)

lemma home_pendant (b : N.Binary) (hh : h ∈ N.reticulations) (hv : v ∈ pendant N h) :
    home N v = h := home_eq b (mem_insert.mpr (.inr hh)) (mem_filter.mp hv).2

lemma fibers (b : N.Binary) (f : ℕ → ℕ) :
    (∑ v ∈ N.nodes.erase N.root, f v) =
      (∑ v ∈ (rootComponent N).erase N.root, f v) +
        ∑ h ∈ N.reticulations, ∑ v ∈ pendant N h, f v := by
  have hm (v) (hv : v ∈ N.nodes.erase N.root) : home N v ∈ starts N :=
    (home_spec b (mem_erase.mp hv).2).1
  have hbase : ((N.nodes.erase N.root).filter (fun v => home N v = N.root)) =
      (rootComponent N).erase N.root := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hv,e ▸ (home_spec b hv).2⟩⟩
    intro hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,base_node hv⟩,home_base b hv⟩
  rw [← sum_fiberwise_of_maps_to hm f,sum_insert (not_retic_root b),hbase]
  congr 1
  refine sum_congr rfl ?_
  intro h hh
  have he : ((N.nodes.erase N.root).filter (fun v => home N v = h)) = pendant N h := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      have n := (mem_erase.mp hv).2
      exact mem_filter.mpr ⟨n,e ▸ (home_spec b n).2⟩
    intro hv
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨pendant_not_root b hh hv,(mem_filter.mp hv).1⟩,
      home_pendant b hh hv⟩
  rw [he]

end SignedParsimony
