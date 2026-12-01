module
public import PendantKernel.GraftProjection
public import PendantKernel.UniformTransport
@[expose] public section
noncomputable section
namespace PendantKernel

def classOf (groups : Finset (Finset Nat)) (x : Nat) : Finset Nat :=
  (groups.filter (fun g => x ∈ g)).biUnion id

def project (groups : Finset (Finset Nat)) (x : Nat) : Nat := rep (classOf groups x)

theorem partition_group_subset (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (g : Finset Nat) (hg : g ∈ groups) : g ⊆ V := by
  intro x hx
  rw [← good.1]
  exact Finset.mem_biUnion.mpr ⟨g,hg,hx⟩

theorem classOf_eq (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (g : Finset Nat) (hg : g ∈ groups) (x : Nat) (hx : x ∈ g) :
    classOf groups x = g := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨h,hh,hyh⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hh,hxh⟩ := Finset.mem_filter.mp hh
    have heq : h = g := by
      by_contra hne
      exact Finset.disjoint_left.mp (good.2.2 h hh g hg hne) hxh hx
    simpa [heq] using hyh
  · intro hy
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hx⟩,hy⟩

theorem classOf_spec (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (x : Nat) (hx : x ∈ V) :
    classOf groups x ∈ groups ∧ x ∈ classOf groups x := by
  rw [← good.1] at hx
  obtain ⟨g,hg,hxg⟩ := Finset.mem_biUnion.mp hx
  rw [classOf_eq V Q groups good g hg x hxg]
  exact ⟨hg,hxg⟩

theorem project_mem (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (x : Nat) (hx : x ∈ V) :
    project groups x ∈ classOf groups x := by
  exact rep_mem _ (good.2.1 _ (classOf_spec V Q groups good x hx).1).1

theorem project_in_reps (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (x : Nat) (hx : x ∈ V) : project groups x ∈ groups.image rep := by
  exact Finset.mem_image_of_mem rep (classOf_spec V Q groups good x hx).1

theorem project_fixed (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (g : Finset Nat) (hg : g ∈ groups) :
    project groups (rep g) = rep g := by
  rw [project,classOf_eq V Q groups good g hg (rep g) (rep_mem g (good.2.1 g hg).1)]

theorem project_eq_rep_iff (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (x : Nat) (hx : x ∈ V) (g : Finset Nat) (hg : g ∈ groups) :
    project groups x = rep g ↔ x ∈ g := by
  constructor
  · intro h
    have ceq := partition_rep_injective V Q groups good
      (classOf_spec V Q groups good x hx).1 hg h
    simpa only [ceq] using (classOf_spec V Q groups good x hx).2
  · intro h
    rw [project,classOf_eq V Q groups good g hg x h]

theorem partition_aligned (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (roots : Nat → Tree) (U : Tree)
    (input : valid (groups.image rep) U) (inner : ∀ g ∈ groups, valid g (roots (rep g)))
    (q : Finset Nat) (hq : q ⊆ V) : Aligned roots U q (project groups) := by
  constructor
  · intro x hx
    have h := project_in_reps V Q groups good x (hq hx)
    rw [← input.2] at h
    simpa using h
  · intro x hx i hi
    have hi' : i ∈ groups.image rep := by rw [← input.2]; simpa using hi
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi'
    rw [(inner g hg).2]
    exact (project_eq_rep_iff V Q groups good x (hq hx) g hg).symm

theorem repeated_of_noninjective (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (q : Finset Nat) (hq : q ⊆ V)
    (notinj : ¬Set.InjOn (project groups) q) :
    ∃ g ∈ groups, 2 ≤ (q ∩ g).card := by
  classical
  obtain ⟨x,hx,y,hy,heq,hne⟩ := by
    simpa only [Set.InjOn, not_forall, not_imp] using notinj
  let g := classOf groups x
  have hg := (classOf_spec V Q groups good x (hq hx)).1
  have hxg := (classOf_spec V Q groups good x (hq hx)).2
  have hyg : y ∈ g := (project_eq_rep_iff V Q groups good y (hq hy) g hg).mp heq.symm
  refine ⟨g,hg,?_⟩
  have hc : 1 < (q ∩ g).card := Finset.one_lt_card.mpr
    ⟨x,Finset.mem_inter.mpr ⟨hx,hxg⟩,y,Finset.mem_inter.mpr ⟨hy,hyg⟩,hne⟩
  omega

end PendantKernel
