module

public import ChordalLassos.Main

/-! Exact Challenge statements proved by the source-reviewed library.
No Lean compilation or kernel verification has been performed. -/

@[expose] public section

namespace ChordalLassosChallenge

open ChordalLassos
universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

theorem cover_erase (B : BinaryBranchSystem X I) (G : CordGraph X)
    {S : Finset X} {v : I} {x : X} (hx : x ∈ S)
    (hc : Covers B G S) (hv : Active B.branch S v)
    (hs : SingletonBranch B.branch S v x) (hsi : SimplicialOn G S x) :
    Covers B G (S.erase x) := by
  exact ChordalLassos.cover_erase B G hx hc hv hs hsi

theorem chordal_cover_iff_triplet (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hch : ChordalOn G S) :
    Covers B G S ↔ TripletCover B G S := by
  exact ChordalLassos.chordal_cover_iff_triplet B G S hch

theorem parent_quartets (B : BinaryBranchSystem X I) {S : Finset X}
    {v : I} {x y z : X} (hs : SingletonBranch B.branch S v x)
    (cxy : B.branch v x ≠ B.branch v y)
    (cxz : B.branch v x ≠ B.branch v z)
    (cyz : B.branch v y ≠ B.branch v z) :
    ∀ w ∈ S.erase x, w ≠ y → w ≠ z →
      Quartet B x y w z ∨ Quartet B x z w y := by
  exact ChordalLassos.parent_quartets B hs cxy cxz cyz

theorem closure_extension {Q : X → X → X → X → Prop}
    {H : Finset (X × X)} {S : Finset X} {x y z : X}
    (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z)
    (hc : CompleteClosure Q (CordRel H) S)
    (hq : ∀ w ∈ S, w ≠ y → w ≠ z → Q x y w z ∨ Q x z w y) :
    CompleteClosure Q (CordRel (FreshExtension H x y z)) (insert x S) := by
  exact ChordalLassos.closure_extension hy hz hyz hc hq

theorem fresh_card {H : Finset (X × X)} {S : Finset X} {x y z : X}
    (hOn : EdgesOn H S) (hx : x ∉ S) (hyz : y ≠ z) :
    (FreshExtension H x y z).card = H.card + 2 := by
  exact ChordalLassos.fresh_card hOn hx hyz

theorem tight_shelling (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hsize : 3 ≤ S.card) (hch : ChordalOn G S)
    (hc : Covers B G S) :
    ∃ H : Finset (X × X), EdgesOn H S ∧ EdgesIn H G ∧ NoReverse H ∧
      H.card = 2 * S.card - 3 ∧ CompleteClosure (Quartet B) (CordRel H) S := by
  exact ChordalLassos.tight_shelling B G S hsize hch hc

theorem quartet_value_forced {d e : X → X → ℝ} {a b c w : X}
    (he : SymmetricDistance e) (hf : FourPoint e)
    (hstrict : d a b + d c w < d a w + d b c)
    (hequal : d a c + d b w = d a w + d b c)
    (hab : e a b = d a b) (hcw : e c w = d c w)
    (haw : e a w = d a w) (hbc : e b c = d b c)
    (hbw : e b w = d b w) : e a c = d a c := by
  exact ChordalLassos.quartet_value_forced he hf hstrict hequal hab hcw haw hbc hbw

theorem complete_closure_unique {Q : X → X → X → X → Prop}
    {E : X → X → Prop} {S : Finset X} (hc : CompleteClosure Q E S)
    {d e : X → X → ℝ} (hd : SymmetricDistance d) (he : SymmetricDistance e)
    (hf : FourPoint e) (hq : StrictQuartets Q d)
    (hobs : ∀ a b, E a b → e a b = d a b) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → e a b = d a b := by
  exact ChordalLassos.complete_closure_unique hc hd he hf hq hobs

theorem tight_distance_certificate (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hsize : 3 ≤ S.card) (hch : ChordalOn G S)
    (hc : Covers B G S) :
    ∃ H : Finset (X × X), EdgesOn H S ∧ EdgesIn H G ∧ NoReverse H ∧
      H.card = 2 * S.card - 3 ∧
      ∀ d e : X → X → ℝ, SymmetricDistance d → SymmetricDistance e →
        FourPoint e → StrictQuartets (Quartet B) d →
        (∀ a b, CordRel H a b → e a b = d a b) →
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → e a b = d a b := by
  exact ChordalLassos.tight_distance_certificate B G S hsize hch hc

theorem opposite_attachment_invariance (a b middle t sa sb : ℝ)
    (hopposite : sa + sb = 0) :
    (a + t * sa) + middle + (b + t * sb) = a + middle + b := by
  exact ChordalLassos.opposite_attachment_invariance a b middle t sa sb hopposite

end ChordalLassosChallenge
