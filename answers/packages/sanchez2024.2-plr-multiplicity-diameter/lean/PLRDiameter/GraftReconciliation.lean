module

public import PLRDiameter.Graft
public import PLRDiameter.SpeciesValidity

@[expose] public section

namespace PLRDiameter.SpeciesShape

theorem graft_reconciled {T : Finset Path} {S : SpeciesShape} {p : Path}
    {c : Path → Nat} {g : GeneTree Gene} (hg : S.graft p c = some g)
    (hcover : ∀ s ∈ S.leaves p, s ∈ T) : g.Reconciled T assignment := by
  induction S generalizing p g with
  | tip =>
      have hp : p ∈ T := hcover p (by simp [leaves])
      cases hc : c p with
      | zero => simp [graft, hc] at hg
      | succ n =>
          have he : copies p n = g := by simpa [graft, hc] using hg
          subst g
          exact copies_reconciled hp n
  | fork l r ihl ihr =>
      have hleft : ∀ s ∈ l.leaves (p ++ [false]), s ∈ T := by
        intro s hs
        exact hcover s (List.mem_append.mpr (Or.inl hs))
      have hright : ∀ s ∈ r.leaves (p ++ [true]), s ∈ T := by
        intro s hs
        exact hcover s (List.mem_append.mpr (Or.inr hs))
      cases hgl : l.graft (p ++ [false]) c with
      | none =>
          cases hgr : r.graft (p ++ [true]) c with
          | none => simp [graft, hgl, hgr] at hg
          | some gr =>
              have he : gr = g := by simpa [graft, hgl, hgr] using hg
              subst g
              exact ihr hgr hright
      | some gl =>
          cases hgr : r.graft (p ++ [true]) c with
          | none =>
              have he : gl = g := by simpa [graft, hgl, hgr] using hg
              subst g
              exact ihl hgl hleft
          | some gr =>
              have he : GeneTree.node p .speciation [gl, gr] = g := by
                simpa [graft, hgl, hgr] using hg
              subst g
              have hvl := ihl hgl hleft
              have hvr := ihr hgr hright
              have hpl := graft_species_prefix hgl
              have hpr := graft_species_prefix hgr
              obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil ((SpeciesShape.fork l r).leaves p)
                (leaves_nonempty (SpeciesShape.fork l r) p)
              simp only [GeneTree.Reconciled]
              refine ⟨by simp, ?_, ⟨s, hcover s hs, leaves_prefix (SpeciesShape.fork l r) p hs⟩, ?_, ?_⟩
              · simpa using And.intro hvl hvr
              · have hpl' := (List.prefix_append p [false]).trans hpl
                have hpr' := (List.prefix_append p [true]).trans hpr
                simpa using And.intro hpl' hpr'
              · intro _
                exact ⟨gl, gr, rfl, Or.inl ⟨hpl, hpr⟩⟩

theorem graft_admissible {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (hg : S.graft p c = some g) :
    g.Admissible (S.leaves p).toFinset assignment := by
  constructor
  · exact graft_reconciled hg (fun s hs => List.mem_toFinset.mpr hs)
  · rw [graft_leaves hg]
    exact genes_nodup S p c

end PLRDiameter.SpeciesShape
