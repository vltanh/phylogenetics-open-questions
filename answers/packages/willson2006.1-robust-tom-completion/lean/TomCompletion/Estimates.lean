module

public import TomCompletion.Parents

@[expose] public section
namespace TomCompletion

noncomputable section

variable {V : Type*} [SemilatticeInf V] [OrderBot V] {X : Set V}

theorem hybrid_error {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) (a b x y c d : X)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) :
    let G := overlap D root
    |G a b - G x c - G y d + G c d -
      (H (a.val ⊓ b.val) - H (x.val ⊓ c.val) - H (y.val ⊓ d.val) +
        H (c.val ⊓ d.val))| ≤ 3 * ε := by
  have h₁ := overlap_exact H h0 root a b hr
  have h₂ := overlap_exact H h0 root x c hr
  have h₃ := overlap_exact H h0 root y d hr
  have h₄ := overlap_exact H h0 root c d hr
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hD root a)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hD root b)
  obtain ⟨hab₁, hab₂⟩ := abs_le.mp (hD a b)
  obtain ⟨hxc₁, hxc₂⟩ := abs_le.mp (hD x c)
  obtain ⟨hyd₁, hyd₂⟩ := abs_le.mp (hD y d)
  obtain ⟨hcd₁, hcd₂⟩ := abs_le.mp (hD c d)
  dsimp [overlap] at h₁ h₂ h₃ h₄ ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem regular_estimate [Fintype V] {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D (depth h) ε)
    (root : X) (hr : root.val = ⊥) (a b x c : X) (hx : x = a ∨ x = b)
    (hp : OneParent (x.val ⊓ c.val) (a.val ⊓ b.val)) :
    let G := overlap D root
    |clipped (G a b - G x c) - h (a.val ⊓ b.val)| ≤ 2 * ε := by
  apply clipped_error (hT.2.1 _)
  rw [one_parent_origin h hp]
  exact shared_error (depth_bot h hT.1) hD root hr a b x c hx

theorem hybrid_estimate [Fintype V] (hb : BreadthTwo (V := V))
    {h : V → ℝ} (hT : TomOrigins h)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D (depth h) ε)
    (root : X) (hr : root.val = ⊥) (a b x y c d : X)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hpq : TwoParents (x.val ⊓ c.val) (y.val ⊓ d.val) (a.val ⊓ b.val)) :
    let G := overlap D root
    |clipped (G a b - G x c - G y d + G c d) - h (a.val ⊓ b.val)| ≤ 3 * ε := by
  apply clipped_error (hT.2.1 _)
  rw [two_parent_origin h hpq, witness_intersection hb hx hy hpq]
  exact hybrid_error (depth_bot h hT.1) hD root hr a b x y c d hx hy

theorem weight_positive {w what δ ε : ℝ} (hw : δ ≤ w) (hsep : 3 * ε < δ)
    (he : |what - w| ≤ 3 * ε) : 0 < what := by
  linarith [(abs_le.mp he).1]

theorem support_test {w what δ ε : ℝ} (hw : w = 0 ∨ δ ≤ w) (hsep : 6 * ε < δ)
    (he : |what - w| ≤ 3 * ε) : 3 * ε < what ↔ 0 < w := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  rcases hw with rfl | h <;> constructor <;> intro h' <;> linarith

end

end TomCompletion
