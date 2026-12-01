module
public import PendantKernel.KeptPartition
@[expose] public section
namespace PendantKernel

theorem kept_reps_spec (groups : Finset (Finset Nat)) (keep : Finset Nat → Finset Nat)
    (r : Nat) (hr : r ∈ (groups.image keep).image rep) :
    ∃ g ∈ groups, r = rep (keep g) := by
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hh
  exact ⟨g,hg,rfl⟩

theorem kept_rep_project (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (K : Nat) (pos : 0 < K) (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K)
    (g : Finset Nat) (hg : g ∈ groups) : project groups (rep (keep g)) = rep g := by
  have hr := rep_mem (keep g) (keep_nonempty V Q groups good K pos keep sizes g hg)
  have hrG := (sizes g hg).1 hr
  exact (project_eq_rep_iff V Q groups good _
    (partition_group_subset V Q groups good g hg hrG) g hg).mpr hrG

theorem kept_reps_subset (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (K : Nat) (pos : 0 < K) (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K) :
    (groups.image keep).image rep ⊆ V := by
  intro r hr
  obtain ⟨g,hg,rfl⟩ := kept_reps_spec groups keep r hr
  exact partition_group_subset V Q groups good g hg ((sizes g hg).1
    (rep_mem _ (keep_nonempty V Q groups good K pos keep sizes g hg)))

theorem kept_reps_image (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (K : Nat) (pos : 0 < K) (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K) :
    ((groups.image keep).image rep).image (project groups) = groups.image rep := by
  ext r
  constructor
  · intro hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨g,hg,rfl⟩ := kept_reps_spec groups keep s hs
    rw [kept_rep_project V Q groups good K pos keep sizes g hg]
    exact Finset.mem_image_of_mem rep hg
  · intro hr
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨rep (keep g),Finset.mem_image_of_mem rep
      (Finset.mem_image_of_mem keep hg),kept_rep_project V Q groups good K pos keep sizes g hg⟩

theorem kept_reps_inj (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (K : Nat) (pos : 0 < K) (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K) :
    Set.InjOn (project groups) ((groups.image keep).image rep) := by
  intro r hr s hs heq
  obtain ⟨g,hg,rfl⟩ := kept_reps_spec groups keep r hr
  obtain ⟨h,hh,rfl⟩ := kept_reps_spec groups keep s hs
  rw [kept_rep_project V Q groups good K pos keep sizes g hg,
    kept_rep_project V Q groups good K pos keep sizes h hh] at heq
  have gh := partition_rep_injective V Q groups good hg hh heq
  rw [gh]

theorem kept_mass_cap (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (K : Nat) (pos : 0 < K)
    (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K)
    (r : Nat) (hr : r ∈ (groups.image keep).image rep) :
    mass (groups.image keep) r = min K (mass groups (project groups r)) := by
  obtain ⟨g,hg,rfl⟩ := kept_reps_spec groups keep r hr
  rw [mass_rep (groups.biUnion keep) Q (groups.image keep)
    (kept_partition V Q groups wf good K pos keep sizes) (keep g) (Finset.mem_image_of_mem keep hg),
    kept_rep_project V Q groups good K pos keep sizes g hg,mass_rep V Q groups good g hg]
  simpa only [min_comm] using (sizes g hg).2

end PendantKernel
