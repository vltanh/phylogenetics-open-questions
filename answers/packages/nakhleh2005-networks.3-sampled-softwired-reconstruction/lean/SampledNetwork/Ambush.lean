module

public import SampledNetwork.Rare

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

namespace Damage

variable {m g : ℕ} {P : Type} [Fintype P] [DecidableEq P]

def data (send : (Fin g → Option Bool) → Finset P)
    (r : Word g) (a : Flags m g) := fun i => send (reveal r a i)

lemma worst_case (b : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1/2)
    (send : (Fin g → Option Bool) → Finset P) (allowed : Finset P → Prop)
    (clean : ∀ r a i, allowed (data (m := m) send r a i))
    (loss : Word g → (Fin m → Finset P) → ℝ) (nn : ∀ r x, 0 ≤ loss r x)
    (error : ∀ r s, r ≠ s → ∀ y, 1 ≤ loss r y + loss s y) :
    ∃ r, ∃ A : (Fin m → Finset P) → Fin m → Finset P, (∀ x, valid allowed b x (A x)) ∧
      (1 - (1-sparseTail m η b)^g)/2 ≤
      ∑ a : Flags m g, flagMass η a * loss r (A (data send r a)) := by
  choose A good best using fun r => adversary allowed b (loss r)
  let l := fun r a => loss r (A r (data send r a))
  have pairs (a : Flags m g) (h : scarce b a) : ∃ j, ∀ r, 1 ≤ l r a + l (flip j r) a := by
    obtain ⟨j,hj⟩ := h
    refine ⟨j,fun r => ?_⟩
    obtain ⟨z,hz,hy⟩ := middle (clean r a) (clean (flip j r) a) (close j r a send hj)
    exact le_trans (error _ _ (distinct j r) z)
      (add_le_add (best r _ _ hz) (best _ _ _ hy))
  obtain ⟨r,lower⟩ := average η hη l (fun _ _ => nn _ _) pairs
  exact ⟨r,A r,good r,lower⟩

end Damage

end

end SampledNetwork
