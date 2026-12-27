module

public import NearStack.RecJunction

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

lemma Test.transport (h : Test N a b W c) (hN : N.Normal) (hM : M.Normal)
    (he : N.leaves = M.leaves) (hs : SameTriples N M) : Test M a b W c := by
  have eq (x y z) (hx : x ∈ N.leaves) (hy : y ∈ N.leaves) (hz : z ∈ N.leaves) :
      Pair N x y z ↔ Pair M x y z :=
    ⟨fun t => t.transport hM hs he hx hy hz,fun t =>
      t.transport hN (fun _ _ _ => (hs _ _ _).symm) he.symm (he ▸ hx) (he ▸ hy) (he ▸ hz)⟩
  have L := h.left
  have Rb := h.right
  have f (x) (hx : x ∈ W) := (h.inside _ hx).1
  have hc := h.chosen
  constructor
  · exact h.ne
  · exact he ▸ L
  · exact he ▸ Rb
  · exact h.chosen
  · rw [← he]
    exact h.inside
  · rw [← he]
    intro y hy ya yb
    exact (eq _ _ _ L Rb hy).mp (h.all _ hy ya yb)
  · rw [← he]
    intro c hc y hy yw yb
    exact (eq _ _ _ Rb (f _ hc) hy).mp (h.other _ hc _ hy yw yb)
  · intro c hc t
    exact h.forbid _ hc ((eq _ _ _ L (f _ hc) Rb).mpr t)
  · intro c hc w hw t
    exact h.exclude _ hc _ hw ((eq _ _ _ Rb (f _ hc) (f _ hw)).mpr t)
  · rw [← he]
    intro x hx y hy xb yb t
    exact (eq _ _ _ hx hy Rb).mp (h.outA _ hx _ hy xb yb ((eq _ _ _ hx hy L).mpr t))
  · rw [← he]
    intro x hx y hy xb yb t
    exact (eq _ _ _ hx hy Rb).mp (h.outC _ hx _ hy xb yb ((eq _ _ _ hx hy (f _ hc)).mpr t))
  · rw [← he]
    intro x hx y hy xb yb t
    exact (eq _ _ _ Rb hx hy).mp (h.moveA _ hx _ hy xb yb ((eq _ _ _ L hx hy).mpr t))
  · rw [← he]
    intro x hx y hy xb yb t
    rcases h.moveC _ hx _ hy xb yb ((eq _ _ _ (f _ hc) hx hy).mpr t) with p|⟨w,hw,p⟩
    · exact .inl ((eq _ _ _ Rb hx hy).mp p)
    exact .inr ⟨w,hw,(eq _ _ _ (f _ hc) hx (f _ hw)).mp p⟩
  · rw [← he]
    intro x hx xb t
    exact (eq _ _ _ L hx Rb).mp (h.pullA _ hx xb ((eq _ _ _ Rb hx (f _ hc)).mpr t))
  · rw [← he]
    intro x hx xb t
    exact (eq _ _ _ (f _ hc) hx Rb).mp (h.pullC _ hx xb ((eq _ _ _ Rb hx L).mpr t))

end Recognition
end NearStackProof
