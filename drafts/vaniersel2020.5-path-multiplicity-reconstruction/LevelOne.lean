module
public import FirstMatch
@[expose] public section
namespace MultisetReconstruction
open NetworkDistances LevelTwo
variable {X V W : Type*}

/-- The exchange argument for level one accesses only shortest distances.
Its encoding premise is the shortest-matrix theorem for the two doubles. -/
theorem low_exchange (P : Gadget X V) (Q : Gadget X W) (a : X)
    (inner : ∀ x y, P.inner .low x y = Q.inner .low x y)
    (fit : ∃ l r : ℕ, ∀ x, P.arm .low x+l = Q.arm .low x+r)
    (unique : UniqueConnector (doubled Q P) (doubledTips Q P) (.inl Q.socket) (.inr P.socket))
    (encoded : (∀ i j k, Extreme .low (spectrum (doubled P Q) (doubledTips P Q i) (doubledTips P Q j)) k ↔
      Extreme .low (spectrum (doubled Q P) (doubledTips Q P i) (doubledTips Q P j)) k) →
      ∃ e : doubled P Q ≃g doubled Q P, ∀ i, e (doubledTips P Q i) = doubledTips Q P i) :
    ∃ f : P.graph ≃g Q.graph, f P.socket = Q.socket ∧ ∀ x, f (P.tip x) = Q.tip x := by
  obtain ⟨l,r,h⟩ := fit
  have eq (i j : X ⊕ X) : joinedEntry P Q .low i j = joinedEntry Q P .low i j := by
    cases i with
    | inl x =>
      cases j with
      | inl y => exact inner x y
      | inr y =>
        have hx := h x
        have hy := h y
        simp only [joinedEntry]; omega
    | inr x =>
      cases j with
      | inr y => exact (inner x y).symm
      | inl y =>
        have hx := h x
        have hy := h y
        simp only [joinedEntry]; omega
  obtain ⟨f,hf⟩ := encoded (by
    intro i j k
    have a := joinedEntry_spec P Q .low i j
    have b := joinedEntry_spec Q P .low i j
    rw [← eq] at b
    exact ⟨fun h => extreme_unique h a ▸ b,fun h=>extreme_unique h b ▸ a⟩)
  exact restrict_iso P.connected Q.connected Q.connected P.connected _ _ _ _ _ _ _ _ a f hf unique

end MultisetReconstruction
