module

public import PLRDiameter.SpeciesDefs
public import PLRDiameter.Geometry
public import PLRDiameter.RootifyDefs

@[expose] public section

namespace PLRDiameter.SpeciesShape

theorem copies_species (p : Path) (n : Nat) :
    (copies p n).species assignment = p := by
  cases n <;> simp [copies, GeneTree.species, assignment]

theorem copies_leaves (p : Path) (n : Nat) :
    (copies p n).leaves = (List.range (n + 1)).map (fun i => (p, i)) := by
  induction n with
  | zero => simp [copies, GeneTree.leaves]
  | succ n ih => simp [copies, GeneTree.leaves, ih, List.range_succ]

theorem copies_branching (p : Path) (n : Nat) : (copies p n).Branching := by
  induction n with
  | zero => simp [copies, GeneTree.Branching]
  | succ n ih => simp [copies, GeneTree.Branching, ih]

theorem copies_reconciled {S : Finset Path} {p : Path} (hp : p ∈ S) (n : Nat) :
    (copies p n).Reconciled S assignment := by
  induction n with
  | zero => simpa [copies, GeneTree.Reconciled, assignment] using hp
  | succ n ih =>
      simp only [copies, GeneTree.Reconciled]
      refine ⟨by simp, ?_, ⟨p, hp, List.prefix_refl _⟩, ?_, ?_⟩
      · simp [ih, GeneTree.Reconciled, assignment, hp]
      · intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · subst u
          rw [copies_species]
        · have he : u = GeneTree.leaf (p, n + 1) := by simpa using hu
          subst u
          exact List.prefix_refl _
      · simp

theorem copies_nodup (p : Path) (n : Nat) : (copies p n).leaves.Nodup := by
  rw [copies_leaves]
  exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2)

theorem copies_internal_count (p : Path) (n : Nat) : (copies p n).internals.length = n := by
  induction n with
  | zero => simp [copies, GeneTree.internals]
  | succ n ih => simp [copies, GeneTree.internals, ih]

theorem copies_depth (p : Path) (n : Nat) :
    (copies p n).mapDepthSum assignment = p.length * n := by
  induction n with
  | zero => simp [copies, GeneTree.mapDepthSum, GeneTree.internals]
  | succ n ih =>
      simp only [copies, GeneTree.mapDepthSum, GeneTree.internals, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, List.map_cons, List.map_append,
        List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero,
        GeneTree.species]
      change p.length + (copies p n).mapDepthSum assignment = _
      rw [ih, Nat.mul_succ]
      omega

theorem copies_specCount (p : Path) (n : Nat) : (copies p n).specCount = 0 := by
  induction n with
  | zero => simp [copies, GeneTree.specCount, GeneTree.internals]
  | succ n ih =>
      simpa [copies, GeneTree.specCount, GeneTree.internals, GeneTree.label] using ih

theorem genes_prefix (S : SpeciesShape) (p : Path) (c : Path → Nat)
    {g : Gene} (hg : g ∈ S.genes p c) : p.IsPrefix (assignment g) := by
  induction S generalizing p with
  | tip =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact List.prefix_refl _
  | fork l r ihl ihr =>
      rcases List.mem_append.mp hg with h | h
      · exact (List.prefix_append p [false]).trans (ihl (p ++ [false]) h)
      · exact (List.prefix_append p [true]).trans (ihr (p ++ [true]) h)

theorem genes_nodup (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    (S.genes p c).Nodup := by
  induction S generalizing p with
  | tip =>
      exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2)
  | fork l r ihl ihr =>
      apply List.Nodup.append (ihl _) (ihr _)
      rw [List.disjoint_left]
      intro g hgL hgR
      exact branches_disjoint p (assignment g)
        ⟨genes_prefix l _ c hgL, genes_prefix r _ c hgR⟩

def forestLeaves (o : Option (GeneTree Gene)) : List Gene := o.toList.flatMap GeneTree.leaves

theorem graft_forestLeaves (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    forestLeaves (S.graft p c) = S.genes p c := by
  induction S generalizing p with
  | tip =>
      cases hc : c p with
      | zero => simp [graft, hc, forestLeaves, genes]
      | succ n => simp [graft, hc, forestLeaves, genes, copies_leaves]
  | fork l r ihl ihr =>
      have hl := ihl (p ++ [false])
      have hr := ihr (p ++ [true])
      cases hgl : l.graft (p ++ [false]) c <;>
      cases hgr : r.graft (p ++ [true]) c <;>
      simp_all [graft, forestLeaves, genes, GeneTree.leaves]

theorem graft_leaves {S : SpeciesShape} {p : Path} {c : Path → Nat} {g : GeneTree Gene}
    (hg : S.graft p c = some g) : g.leaves = S.genes p c := by
  simpa [hg, forestLeaves] using graft_forestLeaves S p c

theorem graft_branching {S : SpeciesShape} {p : Path} {c : Path → Nat} {g : GeneTree Gene}
    (hg : S.graft p c = some g) : g.Branching := by
  induction S generalizing p g with
  | tip =>
      cases hc : c p with
      | zero => simp [graft, hc] at hg
      | succ n =>
          have he : copies p n = g := by simpa [graft, hc] using hg
          subst g
          exact copies_branching p n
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
              simp [GeneTree.Branching, ihl hgl, ihr hgr]

theorem graft_none_iff (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    S.graft p c = none ↔ S.genes p c = [] := by
  constructor
  · intro h
    simpa [h, forestLeaves] using (graft_forestLeaves S p c).symm
  · intro h
    cases hg : S.graft p c with
    | none => rfl
    | some g =>
        have hn := GeneTree.leaves_nonempty (graft_branching hg)
        exact False.elim (hn ((graft_leaves hg).trans h))

theorem graft_exists {S : SpeciesShape} {p : Path} {c : Path → Nat}
    (h : S.genes p c ≠ []) : ∃ g, S.graft p c = some g := by
  cases hg : S.graft p c with
  | none => exact False.elim (h ((graft_none_iff S p c).mp hg))
  | some g => exact ⟨g, rfl⟩

theorem graft_species_prefix {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (hg : S.graft p c = some g) : p.IsPrefix (g.species assignment) := by
  induction S generalizing p g with
  | tip =>
      cases hc : c p with
      | zero => simp [graft, hc] at hg
      | succ n =>
          have he : copies p n = g := by simpa [graft, hc] using hg
          subst g
          simp [copies_species]
  | fork l r ihl ihr =>
      cases hgl : l.graft (p ++ [false]) c with
      | none =>
          cases hgr : r.graft (p ++ [true]) c with
          | none => simp [graft, hgl, hgr] at hg
          | some gr =>
              have he : gr = g := by simpa [graft, hgl, hgr] using hg
              subst g
              exact (List.prefix_append p [true]).trans (ihr hgr)
      | some gl =>
          cases hgr : r.graft (p ++ [true]) c with
          | none =>
              have he : gl = g := by simpa [graft, hgl, hgr] using hg
              subst g
              exact (List.prefix_append p [false]).trans (ihl hgl)
          | some gr =>
              have he : GeneTree.node p .speciation [gl, gr] = g := by
                simpa [graft, hgl, hgr] using hg
              subst g
              exact List.prefix_refl _

end PLRDiameter.SpeciesShape
