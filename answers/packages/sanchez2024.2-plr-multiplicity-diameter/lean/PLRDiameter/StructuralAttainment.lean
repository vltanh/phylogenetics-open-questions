module

public import PLRDiameter.StructureDefs
public import PLRDiameter.Main

@[expose] public section

namespace PLRDiameter

namespace GeneTree

variable {G : Type}

theorem rootify_binary {t : GeneTree G} (ht : t.Binary) : (rootify t).Binary := by
  induction t using GeneTree.induct with
  | leaf g => simp [rootify, Binary]
  | node p e ts ih =>
      simp only [Binary] at ht
      simp only [rootify, Binary, List.length_map]
      refine ⟨ht.1, ?_⟩
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact ih u hu (ht.2 u hu)

theorem rootify_idempotent (t : GeneTree G) : rootify (rootify t) = rootify t := by
  induction t using GeneTree.induct with
  | leaf g => simp [rootify]
  | node p e ts ih =>
      simp only [rootify, List.map_map]
      congr 1
      apply List.map_congr_left
      intro u hu
      exact ih u hu

theorem rootify_same_topology (t : GeneTree G) : t.SameTopology (rootify t) := by
  exact (rootify_idempotent t).symm

end GeneTree

namespace SpeciesShape

theorem copies_binary (p : Path) (n : Nat) : (copies p n).Binary := by
  induction n with
  | zero => simp [copies, GeneTree.Binary]
  | succ n ih => simp [copies, GeneTree.Binary, ih]

theorem graft_binary {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (hg : S.graft p c = some g) : g.Binary := by
  induction S generalizing p g with
  | tip =>
      cases hc : c p with
      | zero => simp [graft, hc] at hg
      | succ n =>
          have he : copies p n = g := by simpa [graft, hc] using hg
          subst g
          exact copies_binary p n
  | fork l r ihl ihr =>
      cases hgl : l.graft (p ++ [false]) c with
      | none =>
          cases hgr : r.graft (p ++ [true]) c with
          | none => simp [graft, hgl, hgr] at hg
          | some gr =>
              have he : gr = g := by simpa [graft, hgl, hgr] using hg
              subst g
              exact ihr hgr
      | some gl =>
          cases hgr : r.graft (p ++ [true]) c with
          | none =>
              have he : gl = g := by simpa [graft, hgl, hgr] using hg
              subst g
              exact ihl hgl
          | some gr =>
              have he : GeneTree.node p .speciation [gl, gr] = g := by
                simpa [graft, hgl, hgr] using hg
              subst g
              simp [GeneTree.Binary, ihl hgl, ihr hgr]

end SpeciesShape

open SpeciesShape

/-- Simultaneous component attainment already occurs on two binary trees with
identical leaf-labelled topology, differing only in maps and event labels. -/
theorem exists_structural_capacity_pair (S : SpeciesShape) (c : Path → ℕ)
    (hgenes : S.genes [] c ≠ []) :
    ∃ (t u : GeneTree Gene) (M N : GeneTree Gene → GeneTree Gene),
      t.Binary ∧ u.Binary ∧ t.SameTopology u ∧
      InSpace S c t ∧ InSpace S c u ∧
      t.Matching u M ∧ u.Matching t N ∧
      totalPath assignment t u M N = 2 * J S.leafSet assignment (S.genes [] c) ∧
      totalLabel t u M N = 2 * (S.occupied [] c - 1) := by
  obtain ⟨g, hg⟩ := graft_exists hgenes
  have hga : g.Admissible S.leafSet assignment := graft_admissible hg
  have hleaves : g.leaves.Perm (S.genes [] c) := by rw [graft_leaves hg]
  obtain ⟨hroot, R, hm, hn, hpath, hlabel⟩ :=
    GeneTree.rootify_attainment (species_leafSet S).1 hga
  refine ⟨g, GeneTree.rootify g, GeneTree.rootify, R,
    graft_binary hg, GeneTree.rootify_binary (graft_binary hg),
    GeneTree.rootify_same_topology g,
    ⟨hga, hleaves⟩, ⟨hroot, ?_⟩, hm, hn, ?_, ?_⟩
  · simpa using hleaves
  · have hdepth : g.mapDepthSum assignment =
        J S.leafSet assignment (S.genes [] c) := by
      rw [graft_mapDepthSum hg]
      simpa using (J_genes_eq_belowCapacity S c).symm
    simpa only [hdepth] using hpath
  · simpa only [graft_specCount hg] using hlabel

end PLRDiameter
