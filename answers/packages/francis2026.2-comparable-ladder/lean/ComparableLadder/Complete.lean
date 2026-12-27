module

public import ComparableLadder.Reconstruct

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

theorem Relabel.keep_display (E : N.Relabel M f) (hx : x ∈ N.X)
    (hy : y ∈ N.X) (hz : z ∈ N.X) (h : N.displays x y z) : M.displays x y z := by
  obtain ⟨w,S,h₁,h₂,h₃⟩ := h
  have hq := E.route h₁
  have hu := E.route h₂
  have hv := E.route h₃
  rw [E.start,E.fixes z hz] at hq
  rw [E.fixes x hx] at hu
  rw [E.fixes y hy] at hv
  have hs : f '' Sᶜ ⊆ (f '' S)ᶜ := by
    rintro i ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    exact hu (f.injective e ▸ hv)
  exact ⟨f w,_,hq,hu.mono hs,hv.mono hs⟩

theorem reconstruction_iff (N M : Net) (H : N.normal) (G : M.normal) :
    N.Same M ↔ N.LabelIso M := by
  refine ⟨reconstruction _ _ H G,?_⟩
  rintro ⟨f,E⟩
  refine ⟨E.leafSet,?_⟩
  intro x hx y hy z hz _ _ _
  exact ⟨E.keep_display hx hy hz,E.back.keep_display (E.leafSet ▸ hx)
    (E.leafSet ▸ hy) (E.leafSet ▸ hz)⟩

end Net
end ComparableLadder
