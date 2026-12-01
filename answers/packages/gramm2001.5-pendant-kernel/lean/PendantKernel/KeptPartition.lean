module
public import PendantKernel.Quotient
public import PendantKernel.CertificateRestriction
public import PendantKernel.Caps
@[expose] public section
namespace PendantKernel

theorem keep_nonempty (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (K : Nat) (pos : 0 < K) (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K)
    (g : Finset Nat) (hg : g ∈ groups) : (keep g).Nonempty := by
  have old := Finset.card_pos.mpr (good.2.1 g hg).1
  apply Finset.card_pos.mp
  rw [(sizes g hg).2]
  omega

theorem kept_subset (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (keep : Finset Nat → Finset Nat)
    (sub : ∀ g ∈ groups, keep g ⊆ g) : groups.biUnion keep ⊆ V := by
  intro x hx
  obtain ⟨g,hg,hxg⟩ := Finset.mem_biUnion.mp hx
  exact partition_group_subset V Q groups good g hg (sub g hg hxg)

theorem kept_inter (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (keep : Finset Nat → Finset Nat)
    (sub : ∀ g ∈ groups, keep g ⊆ g) (g : Finset Nat) (hg : g ∈ groups) :
    groups.biUnion keep ∩ g = keep g := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxW,hxg⟩ := Finset.mem_inter.mp hx
    obtain ⟨h,hh,hxh⟩ := Finset.mem_biUnion.mp hxW
    have heq : h = g := by
      by_contra hne
      exact Finset.disjoint_left.mp (good.2.2 h hh g hg hne) (sub h hh hxh) hxg
    simpa only [heq] using hxh
  · intro hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨g,hg,hx⟩,sub g hg hx⟩

theorem kept_partition (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (K : Nat) (pos : 0 < K)
    (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K) :
    partition (groups.biUnion keep) Q (groups.image keep) := by
  classical
  have sub := fun g hg => (sizes g hg).1
  have Wsub := kept_subset V Q groups good keep sub
  refine ⟨?_,?_,?_⟩
  · rw [Finset.image_biUnion]
    rfl
  · intro h hh
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hh
    have keptNonempty := keep_nonempty V Q groups good K pos keep sizes g hg
    refine ⟨keptNonempty,?_⟩
    by_cases one : (keep g).card = 1
    · exact Or.inl one
    · right
      have many : 2 ≤ (keep g).card := by
        have positive := Finset.card_pos.mpr keptNonempty
        omega
      have gmany : 2 ≤ g.card := many.trans (Finset.card_le_card (sub g hg))
      rcases (good.2.1 g hg).2 with gone | ⟨R,cert⟩
      · omega
      · have outside : ∃ o ∈ groups.biUnion keep, o ∉ g := by
          obtain ⟨x,hxV,hxg⟩ := Finset.exists_of_ssubset cert.1
          rw [← good.1] at hxV
          obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hxV
          have jne : j ≠ g := by intro heq; subst j; exact hxg hxj
          obtain ⟨o,ho⟩ := keep_nonempty V Q groups good K pos keep sizes j hj
          exact ⟨o,Finset.mem_biUnion.mpr ⟨j,hj,ho⟩,
            fun hog => Finset.disjoint_left.mp (good.2.2 j hj g hg jne) (sub j hj ho) hog⟩
        obtain ⟨R',hR'⟩ := certificate_restrict V (groups.biUnion keep) g Q R wf cert Wsub outside
          (by rw [kept_inter V Q groups good keep sub g hg]; exact many)
        rw [kept_inter V Q groups good keep sub g hg] at hR'
        exact ⟨R',hR'⟩
  · intro g hg h hh hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hh
    have ij : i ≠ j := fun h => hne (congrArg keep h)
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact Finset.disjoint_left.mp (good.2.2 i hi j hj ij) (sub i hi hxi) (sub j hj hxj)

theorem kept_nonempty (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (hne : V.Nonempty) (K : Nat) (pos : 0 < K)
    (keep : Finset Nat → Finset Nat)
    (sizes : ∀ g ∈ groups, keep g ⊆ g ∧ (keep g).card = min g.card K) :
    (groups.biUnion keep).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  have hg := (classOf_spec V Q groups good x hx).1
  obtain ⟨y,hy⟩ := keep_nonempty V Q groups good K pos keep sizes _ hg
  exact ⟨y,Finset.mem_biUnion.mpr ⟨_,hg,hy⟩⟩

end PendantKernel
