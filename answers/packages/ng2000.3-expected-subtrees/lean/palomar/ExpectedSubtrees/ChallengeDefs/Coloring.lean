import ExpectedSubtrees.ChallengeDefs.Probability

set_option autoImplicit false

namespace ExpectedSubtrees
section
variable {K Ω V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

def ThreeColorable (E : V → V → Prop) : Prop :=
  ∃ color : V → Fin 3, ∀ u v, E u v → color u ≠ color v

def beta (a : K) : K := a + (1 - a) / 3

def GateMarginals (xs : Atoms K Ω) (E : V → V → Prop) (a : K)
    (G : Ω → Prop) (X : Ω → V → Fin 3 → Prop) : Prop :=
  mass xs G = a ∧
  (∀ v c, mass xs (fun x => X x v c) = beta a) ∧
  (∀ v c, mass xs (fun x => G x ∧ X x v c) = a) ∧
  (∀ v c d, c ≠ d → mass xs (fun x => X x v c ∧ X x v d) = a) ∧
  (∀ u v, E u v → ∀ c, mass xs (fun x => X x u c ∧ X x v c) = a)

def gateState (r : Fin 4) : Prop := r = 0

def fourAtoms (a : K) : Atoms K (Fin 4) :=
  [(a,⟨0,by decide⟩),((1-a)/3,⟨1,by decide⟩),((1-a)/3,⟨2,by decide⟩),((1-a)/3,⟨3,by decide⟩)]

def witnessState (color : V → Fin 3) (r : Fin 4) (v : V) (c : Fin 3) : Prop :=
  r = 0 ∨ c.val = ((color v).val + r.val - 1) % 3

end
end
end ExpectedSubtrees
