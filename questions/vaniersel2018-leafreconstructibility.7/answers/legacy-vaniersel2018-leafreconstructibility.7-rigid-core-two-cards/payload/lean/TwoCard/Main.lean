import TwoCard.Generator
import TwoCard.ConfigurationCount
import TwoCard.ConfigurationGraph
import TwoCard.Probability
import TwoCard.OrbitTransfer

/-! Finite endpoints for Partial progress on the two-card almost-all question.
This file deliberately contains no theorem asserting asymptotic reconstruction
of uniform network isomorphism classes. See the explicit scope in the paper.
-/
namespace TwoCard

/-- Existence of the literal raw card is constructed from edge incidences. -/
theorem decoration_raw_card_exists {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} (hc : Simple C) (g : DecorationGeometry C S a b p)
    (x : ℕ) (hx : x ∈ S) :
    Nonempty (LeafDeletion (decorate C S a b p) x
      (decorate C (S.erase x) a b p)) :=
  ⟨decorationDeletion hc g x hx⟩

/-- A primitive-statement wrapper for the actual graph-surgery and defect
lemmas. The reduced marked pairing is extracted, never assumed to preserve
the graph. This endpoint can be copied independently without copying the
proof-bearing implementation of the extraction equivalence. -/
theorem primitive_configuration_graph {Internal : Type*} [Fintype Internal]
    [DecidableEq Internal] (S : Finset ℕ)
    (P : Pairing (OriginalStubs Internal S)) (hE : OriginalEvent P)
    (internalName : Internal ↪ ℕ) :
    ∃ (p : S ↪ Internal) (M : MarkedPairing (StubCore p) S),
      pairingGraph P (originalOwner internalName (fun i : S => i.1)) =
        decorate (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) S
          (markedName S M (fun c : StubCore p => internalName c.1.1) false)
          (markedName S M (fun c : StubCore p => internalName c.1.1) true)
          (parentName S p internalName) ∧
      (Simple (pairingGraph P (originalOwner internalName (fun i : S => i.1))) →
        ¬ Simple (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) →
        ∃ i, MarkedDefect M (fun c : StubCore p => internalName c.1.1) i) := by
  classical
  obtain ⟨p, κ, hleaf, houter⟩ := hE
  let A : OriginalAt p κ := ⟨P, hleaf, houter⟩
  refine ⟨p, A.toRegular.reduce, ?_, ?_⟩
  · exact original_graph_eq_decorate S A internalName
  · intro hs hn
    exact original_nonsimple_core_has_marked_defect A internalName
      (fun i : S => i.1) hs hn

end TwoCard
