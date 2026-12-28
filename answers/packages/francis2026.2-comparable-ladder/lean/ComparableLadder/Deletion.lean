module

public import ComparableLadder.Complete

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

theorem peel_preserves (N : Net) (H : N.normal) (D : Set ℕ) (b : ℕ) (h : N.Peel D b) :
    (N.erase D b).normal ∧
    (∀ x y z, x ∉ D → y ∉ D → z ∉ D →
      ((N.erase D b).displays x y z ↔ N.displays x y z)) ∧
    ∀ v x, v ∉ D → x ∉ D → ((N.erase D b).visible v x ↔ N.visible v x) := by
  exact ⟨h.normal H,fun _ _ _ => h.display_iff H,fun _ _ => h.visible_iff⟩

theorem ordinary_deletion (N : Net) (H : N.normal) (a b p : ℕ) (T : N.Twig a b p)
    (hn : N.root ≠ p) : N.Peel (plain p b) b := by
  exact T.peel H hn

theorem oriented_deletion (N : Net) (H : N.normal) (a b p q r d : ℕ)
    (T : N.Tip a b p q r d) :
    N.Peel (forkDrop p q r b) b ∧
    (N.erase (forkDrop p q r b) b).zone d = N.zone q ∧
    (N.erase (forkDrop p q r b) b).Clear d := by
  exact ⟨T.peel H,T.zone H,T.clear H⟩

end Net
end ComparableLadder
