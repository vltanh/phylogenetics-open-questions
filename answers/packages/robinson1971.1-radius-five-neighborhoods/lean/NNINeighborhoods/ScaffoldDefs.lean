import NNINeighborhoods.Defs
namespace NNINeighborhoods
variable {V E : Type*} [DecidableEq E]

/-- Reachability and exact spheres use actual finite walks, not a supplied
distance function with its desired conclusion as a hypothesis. -/
def ReachWithin (R : V → V → Prop) (r : ℕ) (a b : V) : Prop :=
  ∃ k, k ≤ r ∧ WalkN R k a b

def ExactSphere (R : V → V → Prop) (r : ℕ) (a b : V) : Prop :=
  ReachWithin R r a b ∧ ∀ k, k < r → ¬ ReachWithin R k a b

noncomputable def sphereSet [Fintype V] (R : V → V → Prop) (r : ℕ) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (ExactSphere R r a)

noncomputable def scaffoldSphereSet [Fintype V] (R : V → V → Prop)
    (f : V → Finset E) (r : ℕ) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b => ExactSphere (FixedStep R f (f a ∩ f b)) r a b)

end NNINeighborhoods
