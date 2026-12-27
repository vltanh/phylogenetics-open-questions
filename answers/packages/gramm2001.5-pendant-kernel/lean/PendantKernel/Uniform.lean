module
public import PendantKernel.CertifiedQuartets
@[expose] public section
namespace PendantKernel

/-- The one-member observations do not depend on the member selected. -/
def Uniform (V M : Finset Nat) (Q : Table) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, ∀ x ∈ V\M, ∀ y ∈ V\M, ∀ z ∈ V\M, [x,y,z].Nodup →
    (same Q {a,x,y,z} a x ↔ same Q {b,x,y,z} b x)

theorem certified_uniform (V M : Finset Nat) (Q : Table) (R : Tree)
    (good : Certified V M Q R) : Uniform V M Q := good.2.2.2.2.2.2

theorem partition_uniform (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (g : Finset Nat) (hg : g ∈ groups) : Uniform V g Q := by
  rcases (good.2.1 g hg).2 with one | ⟨R,hR⟩
  · intro a ha b hb x hx y hy z hz nd
    have heq : a = b := Finset.card_le_one.mp (by omega) a ha b hb
    subst b
    rfl
  · exact certified_uniform V g Q R hR

theorem same_symm (Q : Table) (q : Finset Nat) (a b : Nat) :
    same Q q a b ↔ same Q q b a := Iff.comm

theorem same_complement (V : Finset Nat) (Q : Table) (wf : wellFormed V Q)
    (a b c d : Nat) (nd : [a,b,c,d].Nodup)
    (qsub : ({a,b,c,d} : Finset Nat) ⊆ V) :
    same Q {a,b,c,d} a b ↔ same Q {a,b,c,d} c d := by
  have neq : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa [and_assoc] using nd
  have hq : ({a,b,c,d} : Finset Nat).card = 4 := by
    simp [neq.1.1,neq.1.2.1,neq.1.2.2,neq.2.1.1,neq.2.1.2,neq.2.2]
  have w := wf {a,b,c,d} (Finset.mem_powersetCard.mpr ⟨qsub,hq⟩)
  constructor
  · intro h
    rcases (same_pair_iff {a,b,c,d} (Q {a,b,c,d}) hq w.2 w.1 a b
      (by simp) (by simp) neq.1.1).mp h with heq | heq
    all_goals simp [same,heq,neq.1.1,neq.1.2.1,neq.1.2.2,
      neq.2.1.1,neq.2.1.2,neq.2.2,Ne.symm neq.1.2.1,Ne.symm neq.1.2.2,
      Ne.symm neq.2.1.1,Ne.symm neq.2.1.2]
  · intro h
    rcases (same_pair_iff {a,b,c,d} (Q {a,b,c,d}) hq w.2 w.1 c d
      (by simp) (by simp) neq.2.2).mp h with heq | heq
    all_goals simp [same,heq,neq.1.1,neq.1.2.1,neq.1.2.2,
      neq.2.1.1,neq.2.1.2,neq.2.2,Ne.symm neq.1.2.1,Ne.symm neq.1.2.2,
      Ne.symm neq.2.1.1,Ne.symm neq.2.1.2]

end PendantKernel
