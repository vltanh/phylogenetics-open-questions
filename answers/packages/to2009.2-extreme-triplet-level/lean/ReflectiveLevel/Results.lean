module

public import ReflectiveLevel.Amplify
public import ReflectiveLevel.Agreement

@[expose] public section

namespace ReflectiveLevel

theorem restriction_preserves_profile {X : Type} [Fintype X] {s : ℕ}
    (N : Network X s) (binary : Binary N)
    (Y : Finset X) (nonempty : Y.Nonempty) (k : ℕ) (cap : LevelAtMost N k) :
    ∃ (t : ℕ) (M : Network {x // x ∈ Y} t), Binary M ∧ LevelAtMost M k ∧
      ∀ a b c : {x // x ∈ Y}, Displays M a b c ↔ Displays N a.val b.val c.val := by
  have := nonempty.to_subtype
  obtain ⟨t,M,b,c,p⟩ := restriction binary cap (@Subtype.val_injective X (· ∈ Y))
  refine ⟨t,M,b,c,?_⟩
  rw [p];exact fun _ _ _ => Iff.rfl

theorem factor_containment {X : Type} [Fintype X] [Nonempty X]
    (T : Profile X) (wf : WellFormed T) (dense : Dense T)
    (H : Hierarchy X) (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  exact (factor_with_nonempty T wf dense H canonical uniform k).trans
    (and_iff_right (inferInstance : Nonempty X))

theorem sn_trivial_reticulation_bound {X : Type} [Fintype X]
    (T : Profile X) (_wf : WellFormed T) (_dense : Dense T)
    (trivial : SNTrivial T) (k : ℕ) (feasible : ConsistentCap T k) :
    ∃ (t : ℕ) (N : Network X t), Binary N ∧ ReticulationCount N ≤ k ∧ Contains T (Displays N) := by
  exact (budget_iff trivial).mp feasible

theorem universal_cap (q : ℕ) (nonempty : 1 ≤ q) :
    ∃ (t : ℕ) (N : Network (Fin q) t), Binary N ∧ ReticulationCount N ≤ q - 1 ∧
      ∀ a b c, DistinctTriple a b c → Displays N a b c := by
  have : Nonempty (Fin q) := ⟨⟨0,nonempty⟩⟩
  obtain ⟨s,N,b,_,m,p⟩ := universal (X:=Fin q)
  rw [Fintype.card_fin] at m
  exact ⟨s,N,b,m,by rw [p];exact fun _ _ _ h => h⟩

theorem binary_size {X : Type} [Fintype X] {s : ℕ}
    (N : Network X s) (binary : Binary N) :
    s + 1 = 2 * Fintype.card X + 2 * ReticulationCount N := by
  exact vertexCount binary

theorem cap_one_agreement {X : Type} [Fintype X]
    (T : Profile X) (reflective : Reflective T) (k : ℕ) (bound : k ≤ 1) :
    ConsistentCap T k ↔ ReflectCap T k := by
  exact agreement reflective bound

theorem five_taxon_gap :
    ConsistentCap Gap 2 ∧ ¬ ConsistentCap Gap 1 ∧ ReflectCap Gap 3 ∧ ¬ ReflectCap Gap 2 := by
  exact ⟨Gap.contains,Gap.no_containment,Gap.reflects,Gap.no_reflection⟩

theorem reflective_uniform {X : Type} [Fintype X]
    (T : Profile X) (H : Hierarchy X)
    (reflective : Reflective T) (canonical : ValidHierarchy T H) :
    UniformQuotients T H := by
  exact uniform_reflection reflective canonical

theorem exact_profile_bound {X : Type} [Fintype X] {s : ℕ}
    (T : Profile X) (trivial : SNTrivial T) (N : Network X s) (binary : Binary N)
    (k : ℕ) (cap : LevelAtMost N k) (fits : Contains T (Displays N)) :
    ∃ t, ∃ M : Network X t, Binary M ∧ LevelAtMost M k ∧ ReticulationCount M ≤ k ∧
      Displays M = Displays N := by
  exact exact_budget trivial binary cap fits

theorem canonical_hierarchy {X : Type} (T : Profile X) :
    ∃ H, ValidHierarchy T H := by
  exact hierarchy_exists T

theorem quotient_trivial {X : Type} [Fintype X] (T : Profile X)
    (wf : WellFormed T) (dense : Dense T) (H : Hierarchy X) (valid : ValidHierarchy T H)
    (A : Finset X) (sn : SNSet T A) (big : 2 ≤ A.card) :
    SNTrivial (Quotient T H A) := by
  exact Node.trivial (T:=T) (H:=H) (A:=A) ⟨wf,dense,valid,sn,big⟩

theorem rank_one_rigidity {X : Type} [Fintype X] {s : ℕ}
    (T : Profile X) (reflective : Reflective T) (trivial : SNTrivial T)
    (N : Network X s) (binary : Binary N) (low : ReticulationCount N ≤ 1)
    (fits : Contains T (Displays N)) : Displays N = T := by
  rw [display_eq binary] at fits ⊢
  exact rank_reflects (graph binary) ((mass_eq binary).le.trans low) reflective trivial fits

end ReflectiveLevel
