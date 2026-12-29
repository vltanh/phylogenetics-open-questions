module

public import IncompleteDistance.Hierarchy

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {C D S : Clade n} {g : ℝ} {x y z r : Fin n}

/-- Binary hierarchy on an active subset, including a gap on pendant edges. -/
structure Frame {n : ℕ} {a : Fin n} (T : Tree n a) (S : Clade n) (g : ℝ) : Prop where
  away : a ∉ S
  root : S ∈ T.clades
  tip : ∀ i ∈ S, {i} ∈ T.clades
  inside : ∀ C ∈ T.clades, C.Nonempty ∧ C ⊆ S
  nested : ∀ C ∈ T.clades, ∀ D ∈ T.clades, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D
  split : ∀ C ∈ T.clades, 1 < C.card → ∃ L ∈ T.clades, ∃ R ∈ T.clades,
    L ∪ R = C ∧ Disjoint L R
  pos : ∀ C ∈ T.clades, g ≤ T.height C
  gap : ∀ C ∈ T.clades, ∀ D ∈ T.clades, C ⊂ D → T.height D + g ≤ T.height C

namespace Frame

theorem valid (f : Frame T (rest a) g) (hg : 0 < g) : T.Valid g := by
  refine ⟨f.root,lt_of_lt_of_le hg (f.pos _ f.root),fun i hi => f.tip i (mem_rest.mpr hi),
    f.inside,f.nested,f.split,?_⟩
  intro C hc D hd ss
  have := f.gap C hc D hd ss
  exact ⟨by linarith,fun _ => by linarith⟩

theorem neq (f : Frame T S g) (hx : x ∈ S) : x ≠ a := by
  intro e; apply f.away; rwa [← e]

theorem ancestor (f : Frame T S g) (hx : x ∈ S) (hy : y ∈ S) :
    T.lca x y ∈ T.clades ∧ x ∈ T.lca x y ∧ y ∈ T.lca x y := by
  let F := T.clades.filter (fun B => x ∈ B ∧ y ∈ B)
  have hf : F.Nonempty := ⟨_,mem_filter.mpr ⟨f.root,hx,hy⟩⟩
  obtain ⟨M,hM,hmin⟩ := exists_min_image F Finset.card hf
  obtain ⟨hm,hxM,hyM⟩ := mem_filter.mp hM
  have eq : T.lca x y = M := by
    refine Subset.antisymm (Tree.Valid.below hm hxM hyM) (Finset.le_inf ?_)
    intro N hn
    obtain ⟨hN,hxN,_⟩ := mem_filter.mp hn
    rcases f.nested M hm N hN with h|h|h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin N hn)).symm.subset
    · exact False.elim (disjoint_left.mp h hxM hxN)
  exact eq.symm ▸ (show M ∈ T.clades ∧ x ∈ M ∧ y ∈ M from ⟨hm,hxM,hyM⟩)

theorem lcaEq (f : Frame T S g) (hc : C ∈ T.clades) (hx : x ∈ C) (hy : y ∈ C)
    (lo : ∀ B ∈ T.clades, x ∈ B → y ∈ B → C ⊆ B) : T.lca x y = C := by
  obtain ⟨hm,hu,hv⟩ := f.ancestor ((f.inside C hc).2 hx) ((f.inside C hc).2 hy)
  exact Subset.antisymm (Tree.Valid.below hc hx hy) (lo _ hm hu hv)

theorem lcaSpan (f : Frame T S g) (hL : C ∈ T.clades) (hR : D ∈ T.clades)
    (h : C ∪ D ∈ T.clades) (dis : Disjoint C D) (hx : x ∈ C) (hy : y ∈ D) :
    T.lca x y = C ∪ D := by
  apply f.lcaEq h (mem_union_left _ hx) (mem_union_right _ hy)
  intro B hb hu hv
  apply union_subset
  · rcases f.nested C hL B hb with s|s|s
    · exact s
    · exact False.elim (disjoint_left.mp dis (s hv) hy)
    · exact False.elim (disjoint_left.mp s hx hu)
  · rcases f.nested D hR B hb with s|s|s
    · exact s
    · exact False.elim (disjoint_left.mp dis hx (s hu))
    · exact False.elim (disjoint_left.mp s hy hv)

end Frame

def inflate (x r : Fin n) (C : Clade n) : Clade n := if x ∈ C then insert r C else C

theorem mem_inflate {i : Fin n} :
    i ∈ inflate x r C ↔ i ∈ C ∨ i = r ∧ x ∈ C := by
  unfold inflate; split <;> simp_all [or_comm]

theorem inflate_mono (r x : Fin n) (sub : C ⊆ D) : inflate x r C ⊆ inflate x r D := by
  intro i hi
  rw [mem_inflate] at hi ⊢
  exact hi.imp (fun k => sub k) (fun e => ⟨e.1,sub e.2⟩)

theorem inflate_root (x r : Fin n) (h : x ∈ S) : inflate x r S = insert r S := by
  simp [inflate,h]

theorem meme {i : Fin n} (h : i ≠ r) : i ∈ inflate x r C ↔ i ∈ C := by
  simp [mem_inflate,h]

theorem erase_inflate (x : Fin n) (fresh : r ∉ C) : (inflate x r C).erase r = C := by
  ext i
  by_cases hi : i = r
  · simp [hi,fresh]
  · simp [hi,meme hi]

end IncompleteDistance
