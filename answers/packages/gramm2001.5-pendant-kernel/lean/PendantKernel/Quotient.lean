module
public import PendantKernel.Averaging
@[expose] public section
namespace PendantKernel

theorem quotient_exact (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (hne : V.Nonempty) (wf : wellFormed V Q) (good : partition V Q groups) :
    optimum V Q = optimum (groups.image rep) Q (mass groups) := by
  classical
  have root_exists (g : Finset Nat) : ∃ R, g ∈ groups →
      valid g R ∧ (g.card = 1 ∨ Certified V g Q R) := by
    by_cases hg : g ∈ groups
    · rcases (good.2.1 g hg).2 with one | ⟨R,cert⟩
      · obtain ⟨R,validR⟩ := valid_exists g (good.2.1 g hg).1
        exact ⟨R,fun _ => ⟨validR,Or.inl one⟩⟩
      · exact ⟨R,fun _ => ⟨cert.2.2.1,Or.inr cert⟩⟩
    · exact ⟨.tip 0,fun h => (hg h).elim⟩
  choose rootFor rootSpec using root_exists
  let roots : Nat → Tree := fun r => rootFor (classOf groups r)
  have inner (g : Finset Nat) (hg : g ∈ groups) :
      valid g (roots (rep g)) ∧ (g.card = 1 ∨ Certified V g Q (roots (rep g))) := by
    dsimp only [roots]
    rw [classOf_eq V Q groups good g hg (rep g) (rep_mem g (good.2.1 g hg).1)]
    exact rootSpec g hg
  apply Nat.le_antisymm
  · obtain ⟨U,validU,costU⟩ := optimum_attained (groups.image rep) Q (mass groups)
      (reps_nonempty V Q groups good hne)
    obtain ⟨validG,costG⟩ := concrete_graft_score V Q groups roots U wf good validU inner
    have h := optimum_le_score V Q (fun _ => 1) (graft roots U) validG
    rwa [costG,costU] at h
  · obtain ⟨T,validT,costT⟩ := optimum_attained V Q (fun _ => 1) hne
    have h := weighted_optimum_le_score V Q groups hne wf good T validT
    rwa [costT] at h

end PendantKernel
